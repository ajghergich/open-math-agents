"""Three-hexagon lower bound for the spin-1/2 triangular Heisenberg antiferromagnet (J = 1, bonds counted once).

Built on futurum-dev's two-hexagon certificate (lefttosolve2/open-math-agents PR #223676): their local operator h,
exact local certificate h >= bI - W W^*, dyadic frames and integer positivity test are used unchanged. This file
adds a three-hexagon step on their operator: clipped pair modes for the oriented pair, rotated as whole
inequalities around the triangle of hexagons at (0,0), (1,0), (0,1). Claim: e_0 >= -0.57221.
Assembled by build_run.py from their run.py and tri.py; the two-hexagon finish() below is retained but unused.
"""
import os
for _name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
              "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS",
              "GOTO_NUM_THREADS", "OMP_THREAD_LIMIT"):
    os.environ[_name] = "1"
os.environ["OMP_DYNAMIC"] = "FALSE"
import sys
sys.dont_write_bytecode = True
import base64
import itertools
import json
import math
import resource
import time
import zlib
from collections import defaultdict
from fractions import Fraction

import numpy as np

N = 19
LOWER = '-0.57221'
CUTOFF = '-0.544'
WGRID = 28
LABELS = ((0, 1), (0, -1), (1, 0), (2, 0), (3, 1), (3, -1))
I64 = 1 << 63
F53 = 1 << 53
PAYLOAD = (
    'c-m}whmz_zwC%Sr28u9LNw(#1i4K@xg9F%vTaS!Q#^lVmKe_vyKHX<-Pu0|nWJ}s<?X_ec{~V|L_2HlY`Ct48{)PYV|NRRQgpi`y'
    '|M&055FHHh97D2*`xt^BLo~xOfThvL5dAO0Lx=>Bg%tQT#N#1`MJ&xg^4D4<9!jw+&vTIbH55EW13+^${cCkDc!(w`hNAdiOTl1A'
    '4p0#P^Xt8jp%g{`J}CSb2CM%W0RJ+<6OaRt;hEoWfnbcoOM~BUQGtCN#{u&9L+Im_B+XI){dy{Rh@@$34gYI||5%(wkfW&IrwkTn'
    '5P}HtzxN9qnj#U+psx+tV68tRfz$u}U-EMc>{1GS9sl27jwK;rS?-Ss|Kepn#u<u6--mxWoyLFYkA1=Thf`Ueq7eK(fj;e^XpTqZ'
    'kK=r}7viNjlK#qse}5T{&jS$2efjI(|D`@&U}(Gy{cZSn7LXjzf4TC@EWl%H|0Gp#oR4#o91VU4KiKfg01DC&k?dE31#f&L0?rGD'
    ';@}Sp(8td3$LOzhNbGzD&_5<V9f1>r`+9@^@(@j7*RjmEqf(zM@ifbRW#H%YpE*VWoK!6OHp6|agabeU27Z;zzyHhs%0ZsR&gOrZ'
    '5M(e%^Bng*HoteEd7dZvA4mOo9`PjgeVG4z9<hkxxF6^F*cS&GyMlt>X82##1xXsxKTpJd#)rah{7LcO?)x#${P8M}^NWGs6ZO*<'
    'KgU1T|9GCn;6hSgnDKiZ>^PiX-?Q=8^AM06V%eXzefS8{I0n=guzWd><azj&VB8-k1#kiApN0A13kdNr_sul;8-jk!1aCm<U-$t%'
    '6v9Qq|24yY<iKAOpOM4KN;5y=`FSRu!~phJe5lVza}a%V(`ON;XpW=5#y^YpW1%18!FtRmK9M-Le?I>OTr5NX!iCSBe_Mc)27~Cg'
    'rM{90kSzJVuzqLv-{Zf|it85Afc#O3=radM$TQ3jD?TP5k1G`XsJM^h;3-IcK?C~AF%oAaAmNXlKi8po7BD}v41Hu7jsp3oJ$-FV'
    'A)15qk6il1LfqeeJ^y>-&$uC6hb;eN=KwPTDB<Cc=>IAPoZUZ?`(xYS_ze9s`X7ykWJvIH*N+JB48XqovFm3M0v@;LAKP-D{$yB|'
    'C4XRfFoBbi1N^t)Pk%xVS2@jn1M^>QfF$k-)VFgozk4LfBkE^hJ}QUDp@+<mgMI=PKmdU6Xz>ece@=Y95Tq&YEnkj<e+)?d82@~n'
    '{A4a1_-5BvC4Zmz1+<?z%_H=M3FO!MBm?>H=@8V$2UIXPlz-XvnQ<icH2Mykp9}pQ|9s(-yHJ>w{KScm>if_5?}DW%j{gqvkp5M!'
    'e<r@F^0UAJ$HMQXvA;}1;77L$HuzWwF%<LNHVA(i$1ptj4hX-u{(Jm$1Bja@_t*NLc<?px`|*#MrAXYD$-gZANFq$q$iFQ9<Zm=d'
    'f}aZoK4mfE_}g>rCoBCq!Tus@B*lWiU-$^le`dJf&4|L4@S_fXF#;5{=5KZIJ7F+E#`O9pn10xR%ZB~V27ep(eVqINsE@oO5f3@;'
    '2V#EGK8m3k{s*AZpY?&;KKM5N8+tJVLSKB1{sx&0%hO++nEUev4DyBhG5&!Gn8g1keqVGgC@G4=M3<$1nD9Z4XpSPk*CzReAr$xJ'
    ')Xxn*oC<^N`pQ)P8~9=r=e`*I2P*vTf*(NjeS-d7|KDfGFS9XSqgnKmLr|X-?`z`s^Phd6q#&gK=#;OmQ#@uD=#O0aS_=0%2>Bl?'
    '{Yra=|5Fd>TfY97_+`asusN1xzmNY)zyFMXat??|I7fXS|DDF)Cw|!w92NI{@{6T1-&qP~uQc})w&@S4!~M}izh3xkY>30?^DX^;'
    'q1%sf=F2h?>#9E%fIrkC=+@MaWc>^$$+I}ke)6eL`ij{lL;uC)KK0bMiSK#@$A|kNcRr7V+ZPKc=7+HP<RX}={;Z!5pJD>RA^5Ev'
    'f{j1e5vC9nMgQo*pHV;zfDrxYwjVnKjz;V^;rZ27aYmxA_RoByO_&G$)@EO-@RPs%nfM)P>H}mr_`~K;)L=OTDE5am`&^&GO@pR>'
    ')cOb8p;+z*srhIM9Q?!i{!pOQ_i^-f5}qSjp7}BSDb~=Rn+5buv;u@EhWc^DU*w(zG>4e)Ui;-v4hQT@c%whiiG?o7eMu4i>qz*d'
    'SXuHvlK1lk+^2pBi_bvfomucj5`XRd>*|5}vjOw%CIFL1=BMQUmDb;9K41923dm6WANly}jZYf!eTM%sjz$cNm>);|>^dY*^We|T'
    '%hyp^lBNEp@V{{+h(CbbUv&LTO8%JrEzg4$J_{0ygCENGPj!6g6B@%m{99vxXE*qd{LkXQ)D6Q?i2h5^|5+PR6i5Fh(!a|b60+2P'
    '&;7->0OA<>FDm~{KVdx&!GBl(eQun<fAs9P)qim+5>t8ZFV^<M?*BYMek8<i&IDPA;NKSq_;uzNi~MVv{DFm-5P>gM@P9b{`}DWB'
    '$uAv<XrBB(HYY!m^2a>=Wjgmo_b7%3e_vw!3CxfA-wOISxy00r`ALM(UvGb(|INd{IwDR9p8C(^*PY1!J^kA*EEY&e!vChkFSq??'
    'n)<HkQVedD0RG3WU(=Y!u|GN*{I2{+9<z@BzWWtWia`|3{kIZ+o$SZ-cb9%d1k*V3zx?~#WyjwSd@la023el{A>}`V{X1HKW&rcI'
    '!2J^~NMd3E{^PRW9>=r;{dIlt0~)x$Zalyrqj-+y`M)nQzG<4j=h-iv_i--FF3|r`onPwhWB&jB`_E*$*{<iC;c>hF=YJTiw>S(M'
    '|Ni68&)ehSpZ|IMv*i1i;du)B{%{Zf`JaD;mKmj8>3$P{%gL3Mn!P7m#%6UDM!ji-*;3^&uo?@Ry=AovxzD{T4l|b1Ga?!eE0g4q'
    '22FB110ky+f&*bJ)q;B`QKl59=>dI2p4VF>I<f65i{<pX1gLIj3_yC#smI#Ua3u;#P}q$I>bjGTx=p=l_!E!T(6w+u)CRUPyIZ%l'
    '2TU><6)v`^86lnQ1FP94pu;`tx;u%VfE=j}&~({>_@wh0DZCy{BqttmGWXh=fCE_u0J0YT_}6Iz<2KW)&q6IRcTrs_Nl1Wum-_&?'
    '+ZQ;*g(3j5KR`)2x<r#PkAP(<U1mheCMw09f#8t+gFnm?G>WFLPrwXF8%<VidUkW%Ju(vZMCj86Y$ae9Qo~Lhft#~PAm2hG0FJ93'
    'xn6lPQU=|-x}Lo=zz*FBb-nk3|Lqk7^VLqzLhPmJ8q??+MryJ^Rn*-aln2=Ic(af^UdZy6>R;<=04miDdkddQ6rbkuP|synf<AoZ'
    'l;Of*wTe?wp<}N*2D|APK#j-aO<s2kg5hdVU3YsTDvvC4RNk@~d|W*Z^%42_h?9EBgh^M@-WHHA4k_r>lf*Q4%ZV!{a=X)7&G<;-'
    'LY0nIjF#XzwQVz%DD>dyNzQ5LT1OyfYXqRCryOxmCN3zl&Oq!W9@}Uk8)97}|FVG6@<ex<9<Tt0x^n=Ajf*R>2?y#eF9863SRy0B'
    'P~`eH-jTVinozfbTg@J`=@HzmjTHbqk0@=(x`5huddvR4(OBwYC#<FO&7PP)?Fv-IkV4>@8IssnMugH5kq)3zm+42s0VZ{_$<1tS'
    '<J_p@1mW9RSIqLHbTuy?l0=F`M&E0bp`jKL*LO9JgV(izwTgD!va_h*<Zr*VtnV5?zPd*MQ9^c#uk;D8XJkU}%`O7ii;!`Rtx$J6'
    ')tM$|%KJRHhq^6g5{{cl8p0Z|78-@KSUA+9*M1uxL!aPyV8Q%&$4ctuxEWLFWLJli;iRzIDm?PH{A`93u6v|ZK0gOXQ+wjt%0H3x'
    'XpZU`FZ#a6<Oen|8BZg*wbD^znHdV!?wD4#iSz}Upg>!vRc-|xvHiwU@yy~R1OxGCwy#uX67sPVk86-957M{-&K2aI8Z8|2YnT~}'
    'u?r5*d0m%$cO+$Y&li4#H-x?+pY8Nck%1LoNXj;;8xz{*vt-DLsYOZ3D)(Eqa05*4TJTqbWw>U9TENj8;!ZRgpP^nKChYu}7?Ime'
    'asziTVHmflZwjL<xz)$*{0NX@x8W9#P9GYC{8W8%Ghjw~M?dZS!x1cMI*%*rpMQS<T`E92dtm6<1@Jlqs7+H7oB-J~stmjqMvcZ@'
    'OrF<=I}u@%(BH1Hc3yarE9J!-kWa!LSceHmZpMTB{Z`M#w907Afv0=RfWtwfpee}_0PE?7w`)QjJf7n&PAzr-rY|`UYURxgRq5Lv'
    '(3TUXUcxrIH9Da^F2nHwaGQbS#=1Buo<MKivxNOdv8|gx@_^7?F)egz$|$6Aj<mDu;^V-&gW_gi^N5?q3|pld4)Hd|4Be7egX4Wa'
    '>~mIL9@UwVOefPXK(1?P91=?*6WSr_E=lstj9Goe?C(Oy6_a8PbaX!sg!*tsu6Hnr>qP2cOm@kmeU3B%$SqSyQWX-oi)aIz(4E6;'
    'ecu7WpSqd41!WBND6Zb2?k5!mK`WM=AZe)_a0)*y00c3H(cqX@bN5_E=o1;1*%i0A<i?i)IGl<@(tq-4t~^^D=XQ2FAh%Ot>JP_+'
    'yKgshr0gZl+^QK{bzJ4ry40h7cO*C*Sq5~i$H94oS)kaSd{pGU1p&yU9e|c+yg8Iq08=}B%0APV(&5$;AfaPv*~tbYG4L&6l*vjs'
    '^-uY{o1gXIC7Ul{!01*N=Ho%3Sg|hRx~oeya(|W71PF_O%{)c+cD&>Pb-z{tH9pO##mo-jq`BN&`B30bho^w61E+&G<Y*nz<E4Y*'
    '-aZX%Vpasl-gN-LVK@d%I<pXVaBK;B_bQRcy@pRUrt!f6H+3iC?S2pS9v&ma-cYOX;Wagw*>AWzx8-)+pU3fYI|;V0kt$FNxw4%;'
    'xD5;)3?jFe2KFw`E^1n?#mLFEkkHaGYlCFQy8xM(EsVmpU&iM{4<x6=R`BqCrI}O0ZRB#Uo$rSg6eZ|nuwE>%We8rk;^gpHh@>l~'
    'iZtD-E-hdY=O!rM2;9E6afUpz%Ppx@367&?04K<3RD=3!RZ(%%P6DMH3019A!ve=p`wjK$-3N`GXa;?=5JaW{Sgx$A>yT6xdZ_}y'
    '4R9X`UoO+3V8)I~jDvmwBiISTUN16PF4_tqJo6dcOlH)+9^Ixds2ao7U1o9&up&v1R6^VLXP)-8T2Y=`nJVnV`x`8qq=n;KeyujN'
    '{p6T7Q?>h^CPCx18oCns-iw+X9R;=ZUM2WdZJvC^&jBWv)lKaX5&M;r>PF98T-=tbH{(Vy;{ciV!I=?z>lwHps)mj`MWzDc{r4Rg'
    '*uDlDGs(t97d?aWEQDiJh^PFa%02MAUWB*r(|CyAiV`?nsgj*OMNiQ8#RKfj(;ICOr-%R`Y4yZreQ@g1WqhDNNCyL?0~qL(QL#1z'
    '#l}Ox;j8Y*PLH#}eU8BZpo9RZNs1Mk+esQ6(!D+0H!F&?@GP}13AH*Lr|xH<#AcFIIiGUsZc?b=#?pvNgL(N42PF>^2V&Kb&k6P3'
    '9u}!_T=Z8FOcI)5d}=eMZnat4oydc_8Y|6t+$I)2m3>^M8z%SG(ej<7$X()m!k*5hX{9C~Fu*cx5GS0FGLv&UZabqWZez<9I6Ovc'
    '?D9?>#I1J%!+NK4zcq$BZqp7+uGdJ$4q!SS(G^sTg|g-<#_TERs?n4x^&XPN+um^vH%hgYi);WsOC2zaEXIMyb&BeCb$yeYjK+cr'
    '`C!nypoV}o#6Z_jtgPyn=m>^nU}9v`IXiRiN5Q2iP^P_pJ$!#uoWWk<z))Jhh`H!;P`nTBinX-E{imaJjj^fq7p6(3({Y^dVIGjG'
    'J1S#O7<3{fYHEmi7nU{=o8ojJSY$-WR!b~o`VOquGR(}%%<8?<bA!87egjzef~cs<fU`|AiE(tGQ<<cd!?`1L0lbMS0H^vvebJXN'
    'hS~}RLQNlo&~l$S9oq*6L?SmV-<MTP3@7iT1wHx#b?=5(=Ix?;=u1Xr<Z+_l(4{^~mTv=iS(MU3KO)vq^g*kjW<-xvrL^~OJa%Vs'
    '7q?bg#gH*;esU{veTZe2gH2+<Bo_yF*$*Wt=q##foqHXQFrvlVpi#UPX>a1z02OO20l&aByGg2LaCD<0mC24Y(Yy^&(0z(hkE?|I'
    'p{Q6phC1M0V%29DgWeCMENi&un7M8D9ojJDsrs1iP+#mR$qO9O8{?>9idYr_mA=oBR4LrZZ4HfFd7kzIu2;Yf^gRlg<r<gvJbX@f'
    'SV>*47Z%%YjGF3cFpZ;<vn)d0xUK@=;GlK6>@cs(%z`{ffcqqb0TD>kx_r@>%yzv^W9Uge1%Hmw-Lf<e^YKCrSN}E-M~`F*6-gdT'
    'l#{$hmA=6O7QsDk*Goqmc!#dmP7!<ToZQuoNyH4Z>%*Dck+HL@I!-*GWd~Gwg{SoxlX8L3%nHG&pn6oznKu(}xWHQE3GXZ11cP4('
    '2$jm=1YWYJTot0~I)&1q($Jxxu17q1@3m#%R@NrYtLOlB2AfD>N?uqDYIYZMp0xsZdL)AjE57}pHg(0xS5b^V#%bj^ePYlW-jQUc'
    'YUFx3C^>T!^zq@ke2O1tIdwfMdw?Xn+R~)Y55UsZCp<!q3fQ%Nx-nY`M<G<s<z=A)2gw3HuUx3O(pmJ~&L~$F^vWq&TP@ms)Y`f?'
    'ExXArX1DGm1Dy&*A&F1!98yLLWQO=tJsK*-;3D~+!)7~)dswE3%}VXxSlJAC*;{?U!)+(@>-3(=oAt5kXHQ*!j5bSrG%%I&<z^93'
    'n@wNPonaLR3iiO!J9RN_yN7TJ+_5Tp9B-Hn6Co_@bPeimdK&})`<&@MFdL3nu_JOaV6}K0ko1KVj3=W3Yl{wOEEQL7v2rq0KS^86'
    'crecjJ5-%v`isWo`m|q=+R0Rr^gb=XeT_FG<qL}=cu@tTh&(^3r&Q?2qXMl+^YZL=h_`Uf#5c&=fbNGR!}_Sv#oS|2qrLS?nelcw'
    '#&%K?@+WIu#10caj$0-Rhp>VhayPE&+0_a?i=8XhOyPB~3Pz)SS0*=A-leKsl_1wIQ4)NtR54`49K45B2Z9<u1V~ent{XkzC|Etg'
    '+ZBU!K6e)M@^AtC21&UyGCW2l&@_XXTYwrZFauo9eL&3{8?2sQ)7fo73aDmtlLeg6Rj;5=<=|nH<VNicXE&QIhA%mux{2LRl$dXA'
    'G38s8q1%iMT;)`fsQxioz$Z}94#k$a*}dA1V>_;MT<m}m8kZ64k3#$gtIs2LW2%0{?4mtDiED3zT~co<Zl!?buzPIa1BoR-yXTOW'
    '4iTPznk{AU98z75d{tH4ZD$+Y+NLS3GM$`JsWv_dK7k_*px6=9trOz9-4RyI)HQ@dMlJ!!Qdoavo3X%h5mP0S1Z*SOa0ikY#}(y8'
    'g_!J}kh1oAfC|U*04aP~(%E-zmUVl$0XZ?80=y7XiO6#-*2%HOj`!3awCKh@vM!V^u(O;#1c$|EG1C?gxNSHEpA!}LDtccP4Elk4'
    'O7D?jvn%kf6lvQdL**V%Hr!1f8p<kyL1vx9h{R&a4L0{69n<)~G#n_<33&73AQqc#gv`>p?M-IZ%bk=e6|8bB6Kf?kMm`IB9V>M`'
    'jorDN){R|q>rQFzNGsa-fD0m{24rZ6)8dTxpc9zwnFXM(XW6=upC9vB!n9RTHcm}6=oDk><t9|XahsmGm1A+L3{RC3#%D|c8MYW9'
    '*T;cEdogHIVmsZuiqY*ARP1dDNrHyk-E9kT7^Rpul>8NdiS7y`@Xm5ebIl9_)mnK~!@|C=bT9}?ls7cRGr6gRiT0MEulSJbg_hGF'
    'ZE!fYRv4P2B1xc~0JJ7%=`0#>Sm3BSdpoP?`lOzpVH|e=Ri$p0lyR0juW-NN3J8TU`gGHRxSl?+(T_tG6nVnN9wO;`Ud{q&T^C`T'
    '5&dPLFjK1E7yghp@;7<IIweDhJV|O8A($H`Z^%Xy&!0fu!V#jnW<#)Y4HMj_rVX0(F(NC>D^XXj=Oh-=bkTLlZBDAJ{py`KQUm-('
    'Ei7gB&;~Reo~oNVbD`)3bHI9GQpV(Mc?yuuKndfpQMa|W=hhG=A$HhaU_wV?ZnLGAY-n@o)M}f?QQcf3Z*LT@W})5<my}`SFakxB'
    'dIY*(3@Rpo#g`}aw`ZE%8siZrZ;3Fl2P;KAHd_mCOr67O7;@d<_R9BWR4f7ejb{kI_D05Skzcf;m+l=`ufw=z>mGI&&w}sPyq>Hb'
    '{Xr5qar^2PTa5&{-Y&4@N#Cl-R>NgrrzT-FH%Q???3psdb0Th2{`0Pe_gl;?#6r7C%hRV2eXDcl%?c8@(9;eaJNb~?>b6TpEMnw@'
    '$Z0tnww!noleb3-lQ*S@mAZQK2|F@{et{6wNazsL(zhw*K&WWrIw{7WA!~W;w`v;t{m`5;JF}<}FCDjn)22k%t&6StlCL{~2#(Nn'
    '-AuX0rRU%8kFW-4G!)h6TP~o<{%NS2W~m5GHX2_#C5)Wo@iq&1<@o5nlj=*|@_i5bX(kFf-G%}WvEx{-tkM_2Qs*MLJi-OgF`K>{'
    'o%#I_@`hU1JqGpVy9qkJ_1+N?>w(Sc=i#^}4M0c1jAsygP1)ONxN&29Twb_(wf3-b$NFPSIPOF;uy9h$tI$XrcXBhlJ%oMr&<O4$'
    'RH`2{I>Ni%xc?$=W$AkIGdkFzbo9#J@@?Cdj75f79-B0PnQVBxuIn-KT-wkeZacnGSXHJZc+7E(#;YSz2HMKFow+S8>k7hMMhEVi'
    '4<CZdtf#hOdX0L<bs1($6$yi2tVt`nVjg#*(!k(VyLN+Bh=3)nm>BQwL75#7(4?DvLFYKqFt}Dy;@VRlP>=T%tr`}Qn2ST)@UJ(H'
    '4Nbx|aOp+I;BZ>?InJ`if&S@$T!$z9p}_BWK(#08sWdo{o8(msF{#xX92><q#zu2CBU06OaO+)1MP*~5Y^}YlOKq10es$3eE*C{L'
    'FBcPd(UFS}Y3x7Ao38b8;L<m3ciLTcFls<E5I2mwhip;ZT@sghdpKFUO9Io217VODXA;ALBwS_~sH6~XvfZ>h*?DZx@bjRojJn~s'
    'ANZ7KG<clY&g{07JtQ?P>Z1b)y4k}G>u@UzrgNF#7TjEZTyC$k{vr;V(@Fxcu@QEYnZ#s8qc2LKZE>0U%?!c8F0%X}Zy%TWZq-sM'
    'm^BqAHLq(=0CyG#T3)G-?)P<m3mv|=7xeos1&Z@X85v>XO4ZFZrn0ri9zLxCBrm|es@r85#|=&=@}|+SYu?g42`|tcX>{j?l?EVd'
    'g5F)sz`4r@^dgBn9>{Q*yshhQl)&g?mX}M=k**0mn{5D?w9{IqvkwE8)#?FzdE>Uc(xgGP9LI1I*<r>2jX(-SF(Tm>gXMJ^)6wxw'
    'mfK|AmHkaPz-bv8Z()hW;pE`9?7&yxrh48xlE;c<Id`LTcUVah#Ve4{lXp#dy!w8!e(pkjmfC3POS9l@Nj-)p)5ZW<7Y296>bb^@'
    ')Ox9O+syWuS8n_d@@5@xi!dh1T^dQX(EvBB>xt|)!X&VW_GoT{Qx;@~H4F2xSV?f0iK(eat}?rWw~osNl>#TSz#5s;z^oYN(Qkw_'
    '4^0BB+ktrD`oxQ-;Rlfv`Yf#Ds=ZZf=srGyc~*M>L9?x;-dqx>)Q<Vyq<@!ivMx{VWFtRa@m0mUbb2q+e`;?G4`)6gZ*`L0w$BZF'
    '&`AIntg$F<R{;4EYYaHt<rS6JxEmG<HUnD;p@r2)56j||-Vf{fbzbPD4zaqM1EkOhJv%rBoCa!MPHSKjhb-oD9D^jq8zV{FWCV-t'
    '7f{ETVy-m3?LjeQC59HQ1**(9d?Gq;GQ-wo0d;~H;imb*6)?2201#_l8MXQdi;Q^`H#s}G&gJGESIlX7TqFmq+0vUcHYNqU$zp!N'
    'TB6$zZt0f(=9Wph(Y3_8cIL{nVWHQ??D-zTDV24_y<Z{7&^?8-(*Yy2w1+Qb<&}}}n00#WIxJ6d-cNFoH7aFc%LEggGdWK%Rd@w3'
    'qOw~4Wk!RGl9|8gPSM_WiuQ&~8NGG?-j4)y$_J;&X+ouwriK|37Ya<RVzZ1hxL;u;sQ8`WyjLR;oaZ{oiSMkx<#S6auP&Cj1)g#M'
    '6tjciI|Cx~r6Sheb$+_kC2X^NDq)r4*Kj#oDo-9eM<U3ar?X*tI+cExBA6j{N&pDu#JJEOJl*J|@6StH1YN`JOw{8zw8ttwt@>Uz'
    '=_3>N7l1We0avL7LSd_u>^bJ6eWguF=|SCq<2-*tmB%2BH>YPpFDqlSuKSFUHB|M3yaD>k2kaEED`=O4TXqlkJU_npxXqhWwtl3c'
    'yC@*3w9s1;q1CW3C(fukm2+h1K%_p>LTF{QeC1Tmoa)unEx0|8yai{{)u^TO#AnI*p0F!hJwZQcs~{&c#%;E*Lg$qZZg3?DD9)jm'
    '){gf=z+!#3avlfdZNUT&{~>SG?~kc~Z`Tkr($yxAF+an+`*~s?GDrbC91aQo{5%Hy3dHBL)1{2l?R_GBK^)`!zf>{yyfvY7vbXm;'
    '({sqpnN5(}OIHD9#&?)it%JGgHaP}%8tj4#+c~)KMj(4}=F8`3-o+Fc2eD438iUTct%kT*mVGGOn6O*mw1)j|GZ3N=G9ML);A4@G'
    'N!bo#*)(OMDy2Vs@3FeMVsf*I_O%rq8eUt{2Z6@RN4B6-%onhybTYU*$djASYbxlS?jCFD7DSbS9b=;v`xsn7;1=1fUuRj0YJ$f0'
    'q4-26Z?`Iu^8nEG_JwXF!~#}C_oZO%o)567*Cf#Fce2nB-V)j?eQrji%NWH$@d6)(@IuPmvOaVcizMKu+q1XTJA%-dR??aF1LI|J'
    'whPMNptW?quc}1<l%=wZ%TO&uV^x46KyWR!dB&}whh>M5k)b09SYo7OIY5I_gUXLz#pQTZY}Y02-p66L;z5($XrfB2FdGV2rP1Oo'
    'kvn+AWM%@xZp+deLA%%)xBKzv#+LDCKz~dOF?>qRh00lY8M^V{tKN<5$=%^c+autiGQ{PT(_Be?@1RJlI$*VDTd-A1R`#uBL>Z3K'
    'YoUP{#oHuqgQ4v7NssIM968weKDl8k?N+=AKfk}=Ke`CWc%o^t+|a?Trg{P7>gwX&*OHaZdpP>gs`IlIKVd1nkC2fQfIu*dJ)Erd'
    'jXmI!dtso|B~L1iB_u5>XCvlfH>C4ULk+b{UT~MwN0WKB0y^in7JL~ygJUleK-LO_Yh6u1V_dEVVv@oVh|3%j+a`;xTu9zfNJeq`'
    'RPsRS636AEYSa6+Ex$1v-(_}_c=CwT+w9}+mS_rjbN&ucEeguqF^z#`yr44Fy$E_wCk#kAwSoSilmTGIUTO+|>iMhXB@c><S;h%>'
    'Bb`lIjCa(g*ox+|7e6=<;SS|8FX(zj4d@gJV9%+lo7QTC1r)hQQUmy|a>D+W7D&W&zFV)t(g;@tlq*!F?CEYLH>+aQy-w^bt~Mz{'
    'NY4FsiWzEjS}KC3I`9EC%=P?m>3{<Ak-3MC_l4b)^RiUPZNpThRJMa(KN!m$XBdE6oUX!PMIsD*bOq<onh!pP?6q_#F+`Hp8AGSk'
    'h@z>k9fFJW72v=)58%DFUiMzGUI`5>$(8D2GWZ%>o`r{J4HSjs#UIP9x1iT%dvF>`Q!Ii|S`QDcrL%Q*4S=5SoGXzbQ7{Vgjo{?>'
    'xPw}yUhsi)p<Xh58z+dcW`@^Y2YB}j_H(tH$Bz9A=srKDW~iCv4YdR28qNMAcA}%Hz<?IYtS=I`jjm-^zMK{T`^-RNeaYgqyjQer'
    'J9-F+T-@Eo2p^R7NduXDH3LX#8HWZOxZqNtHK%mw&dEHHN#5@)!gRPPOz~1t4TJ0A9sG_1tAAcUgwP{|^KjM81|MT~pqNaTz-%$V'
    '^|6ed1nV9O3H|#RcQ4U)aalJt@(Q9;ASX3$Iof9+uxx`-M)GxtlybI*)C!|iD80V}_Tv!4{XNts^M-cA;ysPknY*c|p<Xy`gtU5D'
    '%ge(Qj?3G}XTfL+Z&Cqkql+YKj}h*g2lW8Zi(+tyJq9TuZWqx1<~n^Dw}PrX)V!e|aqG=82CvmFLGG$Cfc3vR_vDRTT(O!{#=0ea'
    'H$s(Xlici9mBX=b`!zbex<Y-y*JjLVbHh~dS)biDo4jSu>q9lalPw(6U5I3(sWCDlZASHTcQs%RH4$9f4{*3dhJXvR+B!WyTE;CD'
    'UIZ;xB#H8i0nVm>ht3i=<+A)N0LuyPJTpa`gvId~K5d1*XS>NXXe6DW#+ZPMr>f*Je(vmAFC7AERSbS9kkXOy%umTkcy{@?mICsn'
    'y;iqkV+M{ktOkPXs^(%h3ny)*gw$-bi;IPoKkoL<ty@6|8bXPwnq7y?v#LIK?j;JGx-gAN=7<a~!IFW;^AuF)C4V?^n~;j85>%zS'
    'sIy_F<Kfo2D+pHDJY!w8I2z&jsrm6u7e(LXUKqDy10>nz#E4f?JM76!0Am*Bjry%B%!%39Rcc&FOkTK=YYH5J@uObBf~JZiJuBlr'
    'H+Q<Yr#&*E_q{wMfNd{>kGM%xHMI!TJqdeb%riiBV+~vZkq)aW;ibBscV8$~rILa^JVn*@sNvTt-S8PSs+AV7GfEAdnl0azx6Y;{'
    '#R%IqwjFyp+8jC!`<WvF74w~?)mU&?2BsIAVl3AAxX}~RWQ7bqeakiRKJf+Jx?qxtVka$KScg%pw7`K%s9SQwr>8;xn&aFx<=`t@'
    '&XfDoZO}_!8oi4<0e@>Pd(l{#<Kv1%9$PIDl1g+BnifHz%;pgMV8EYg6)!cM@%zvSTKYr7&y53uy2h9c6BaaHdka1@?G>(%t{!|*'
    'O=Gg)1V72@Zh*CXodO1;E$53fZE+3dNR9fT6xlZ;H+PqA#5{kJb7kc<iAwt8y~6738rw<7LmU&5W*WM-X}Zd|)&kbM^#G8lE#V|n'
    'EMO!)yfG{mJ@xsz-b#(~xd;87bEa~MlnR*st`7CdT;iE<?1D|5V(DrHNXPyBeH^vhtq3Gf+(=6fw@|!E>_@{(*4IJ;Nv4$jOXe5s'
    'bb6+}LL(AdJtL<zE|>CbDj%D}qZyt6>9$(BQ?)+T-;YSqpT!NLJx|gh;`oYz{iU(e)otr_7T1gAJQ9f~YWhtX6Rr}eHfz%mMJ;Nz'
    '!Vxx}xjfMj<CPNQ4OKur&>HIDUCUz55X<YA+5t7E_*B!0zRKv6W7cgT?l2Kw&k3)N7P`0Gp_4P;FV8@zvw8Y4ymOww$SyUV>@g6}'
    'i1RW^$kBDRv?b>6W7k51XiKeFr4-$GO44QdgzF{j^8TF4oL{Z8{~phmmQy^|Joi{@N11Saby5rsN|EwL<R(v*A}x_W5rd0Ma;{c%'
    'Hwj)rYA8o)?abiLm-$YDlJ|PyxQeG+>+VTsz?o>rh2$oTaphKY!g@KYxZQVhsfJmh0jAQi5^`uya3{^257fPWo^winK^E71pKewQ'
    '4q&p3y`e*6%>p^?=53X6NiVjbBDkkAy61D-3n4eM7ATz?{%w|pGqf({`{eQ1z?i-eyqvyyFSbkU=XpCsh5Yb{u4P89w=dnN0|}J3'
    '0Aoz0d8{w_R@hIy=Ngkm%cD`w!IwYZWK+zrkc=0T^J1rV9k04M{hYpy%qAGt6#3blulT-23H+f^Mwgr%o3G5SNgrZWBs~%>la0ss'
    'ZZowjA$cTF?vV{IO7W-@sa>L*%uE78#(0kx8f-Lf4c3lr5ltfn0Q1~WvxV36E?n!+F>`D0vRixE?MvBoayOq7M6oaly{me)qnP(w'
    'B=asM8dDvWvz(!BtA^Ozs2-uMlPF3?Vs;e{%y@(hg~|y!kt&|=_jwsY-4rK;NvpeE;!2Fd5qUK$v6M2}J$tDvU1QU&`@_H7z@?d$'
    'WodW6NCP;+9P>DeYg}B2;)>gIjZSeeg_r3zCuVgL73FxIuUE-XQBBp|vpOHS47rUkw0g28MNbKv4<?;8ZKJS#Es>le9i#Rj1=R8l'
    'N^a8Omhv2)W)5dWw`IF<(ZS^jMpWhod4EkexkuBi7E#mDDGXo}1rTQWQDQTbGHLLm8N8Le_nwV++fHu3Y_4Ga5~aB0p&+#HZQ?H^'
    '_~1O@2cH{4eY5K>6tdJ)GAy?s_Zzm;+$u)Xway_CJ`(w-nvW~4G#JM$FeIoI9j<i=wSTpBVXVgtKn}&*sj(!kn?)EQDifpqWWi`F'
    'B~G=8;UeFa8GRZ-!Ix4Cw>eB<-l<JiiA|yvpiCz;CZp<GUXG=DVd9@qBa(S^o0j!1Dq~K8c6Q0vNuqw2{iFdCqMtWM$SsmBvTrd0'
    'sM@`n7;@2hy!XmpeKL=6=Su&$A5s;P)U@d+6s6gw$Pl+aL&URB#1@`JLZ2rW`$F}o8}M36-|iuA`Kr$`Ro;bhVS6*>D9bNmR#ab?'
    '`-|ZTujX*C5+!yAtwFLrDOX*$&Xvrf#II+bMrh(Or!8x%9f{FB)KDC6UTq?|r!CQ`*A0<mu14W!V@EpWT@S|XEacruy-`JbZC7K7'
    '<slv_B<j2xje9`JuNDc+WBu6$s?#I{?dfW1_VT#7hKGBE+u2e*wp7|7CAH%2;@Jnvw;QD7#5-4Ns3cp(Vt*1cZs7`PI`z|7lMeBs'
    'uy+<)A!PKfSTSFc>b6ms3d3u4z|3FiaEVz>T5@40C%}+zv>m7yJ#OP9a_XSa9%l4S<tk01QpjCS)6r$ey(^UAG3(If*`Ii2YnZRM'
    'Cai%f{b|ilji<%5(J!4^_fGc!8<$MJF1f|nZk(b{1~Eu^VPm^5sgYYzCQ}4?L1k(z!$WGnC64*fu2%BL(7)Jx3BEdwG_(pAAA2)Q'
    'q~4=i2kp7yqD{E&ZqD|Y9uSw~nzN*^!d)Ko6RMGC(%?ROSKHf5b?0Wpxdj@DsG|(Sk7;P!=^yX$<Wfh)X1~aWtH^XJj*_ailYNYY'
    'Y^I>)xn$_ngH#Bb!|;JjSnWrl%-%!pL$jYI&HE&?3@N+iV3VYZ1G~{XoR3YJ+-~%^RRsC27~1vf)YYRVC{E_*j-g~T!$Y^!g8I>x'
    'sPSDK@3qc6oSGMxGk+osq+JMX8^=?#n{k-Z<tVfWnN%;QB;A<a?j63tx6*)zNC<vGH3q)Vl=w?#+$a%>+EE^o;O@9_o<-YsE&?j8'
    'WZvyfj>OVYtdl!XLoLGAwipXn>AcJzWn%fn@BD#+Kfkcra$WVBHqy<UW9;s7nIQ&r44YcN$|XNM1j_!rHFwQbIlN4Q#yL3w5eZX)'
    '^tvp$xm=k6$;`dv`{h<-owu7Y;b5YIl(pObxm&+^uzN;^x6&=#E$7#XCp&yTJmtJr<4(>RT2JOOWTD{t;c;j+nT2S(w3%f*o84}E'
    '&bYsdiEg}lUM-i^x+<g-Bhr1!``A?;wQg9odOOVq9hM09MxwnK)tT@r+^!h|SmtN-4VJiP1&mhqb#SeEkE4;!KC*-Ikk)#@RZNo^'
    'X`VdG4sK<J?$yjaU+7&!wCNc1z7%&*>paRTV<AR@Qb_W^Y1W<jT>LcD!=0S#%7;E-j*@ZQEB8gttr8=M`o~13lPHg>@DiS-6_>TI'
    '$ZgjgW(F}msx3VvJAP?Iz^Dnxb9lv(sM?zPv)(T6GzMM_=<$}Rsa3Z%Yd<f&hft4Svd8J8<t)xI5RP(#wU;m#T((euO;@#D3hwzR'
    'mBif1b{8<dsBwFknJkJOG9jO%W9Psm)1<Q<?pDPUle^QWi%)=rRyNdRZv^_cLV-!6UHZ!2LN*enTwg&sgT!z5uYEKm7wTN!F3qzd'
    'KW?p}D)+Lw*jiC)+{o1S#5*oGZ__#4wj5?p&BAQ=g6c%<L=e%%^Xg58*0g9+d~9;)9OWl*kF1mK<FPtqgg)&rLMLS)yHaX#dMKA='
    'V{yN<rqTS}tSnF69uJylmSXms-etp07pryF+uzv!x+9g(E5WXuLcOTC2(3+7$Z=wNH?2|Rg}XKq!?pct-ABnD+1%a$x3WqTPH6Dy'
    'R^r`Bk*I8(>dvvQHase0Q`K;O!7?jpJ{LCOLUD!L2Vm^i#!;l~y11q$J$O7#ib8VUmSjH{-D%I)b6sDmxi?9a3bRSASQra~KHYa?'
    '4$;vn92VJ?=mh7v>*S~`oz;v-rh3`G&v}1#A2n^NfA{*}0@$N4-1t$FjZs;j=)-tXV}>F~?1>{~&~H$$QBPCr4@3k6Ju-5oGQ+y1'
    '&V>@XT%HoQ<tx-079Cnyx7So_nM@T`VbO@OdvtSaD4K+qMZJVNV>vq`C|49~+0LLYho?(doy0kY@$wgtd~XVHpRpcBYERo<G@JK?'
    'aY!ND+RzD2vDO@Wey_8bC3nxA&@0qW&`82WJ=q2%UoPxAp1)kT1!vmZtDE*ssw>OhjO@274?<QeNu3}>Ho7jfjY`p?A;5C9XQt!1'
    '`UM(fm=Q-H>2{k*BdxwS)+}opkJ!FF&s3~xdFw!TKr4}1Gc0ual8oNeg0R!?itUd=XMS;_a}tw&wd_!<c2(T7SrZz@bG|9Q><Q=Y'
    'k7hkxq+P+%*37}Rnj^ZHP<s~nDDNRq4wE@_7DiTs^(aGS!S1-!#ofzfY%`;th*4Z*7t4pRtL8~5XRnyCR^+wycsn1l_n8=i&s(Z`'
    '&*)wf8$t0-kG~Jy=(~8vg3#g8<-{Igoly)?#&y%sGD4)TY-N-awPU=)a{J9tCTQ-U6g<BJjusZaMAS>G;qt|;c}Gm1riNUc3)x7@'
    'RrKx?bgH4f`)1mvR+%=Jpy9m6f>Cd0g=eGLcg19>qKu4<?^I%RE9~B9j$oxaF(AhlBLGcd<(jQfTb_H5L1vXKmcg?Wk7;`DdMDBI'
    'v_sK{=A;jUH-nnGgq2L1nu%IPgYzh%L*p5qvS9jZY|q(yyF+eUlbm>asLy(_F?j=`93JYY+^8m1-VlQ0@vTCmS>JkF^Esd8Yv%)c'
    ')RKZsvcX5v*jAy`W<o4a=LfQ+O<h4STB`%jiat>{!b%aVuW6jCyR!tmT;c@USJq|je8G$<vM-cqZ>~{8gdPycr&*;0*XcFU9KQ~o'
    '*UO!()}7v_)_vaR%6LUmU6l^cEP0x8sT<RX5V2l^bh?|pZk|@LWJan=dB*h5iK5$U=U0rVG^}K++R-w!_AncfmK$PVZDLY4dL)yx'
    'Xyl%B>siolKF++^zAS{nYm>VZhY;;~{VSnH9<Kx|-VZF2lj~AAj`b(g3oj#B_FTGosD>h&>mlNm9U*g6+;KZ1>~3A4u1}4VAxwN0'
    'IDBm!m(4S5G^dGcXkj9Gk+RPlEL_P6DpE!`H;HK*@SKd>WTKukkhKz0%<7gWlq@0GZsnxSxy3zZF{zHq6V_xYASrBxGl1IwDSBDI'
    'XKK_sHHI+pr~iNbNC)k^?`pZ@_b<7wY}P3{$?D|zNG`+4C$Y&<t?KK%ZRBXh&lKy*fe?@C9&Ai-oIkhZebOyp?qer}iM^(3R{4l('
    '<qaI1IAQGx&Pv*p!NF@SyQQ{JHx=6kb`H|v{Y|(g5?z5^aPBrD_&I5?Vff;d+??Y{ZUXKT>rz~n>R$HIDOC@tD3^UTJ;53@)tS1b'
    'UkgE=QJ7aQDe^YwE+pf;)8%Ws8lRh|#}4fmTdTGP#kcT$;HGDtES(RbGVf7R{KazJ5p)lY=>qC)vn!umTT5o;ra1~B?+Cn$9iqB-'
    '{?4@CUIoQh{6>A(I|<F*=OSn_QQJiY^LICmt8dvTO_#N`nL;h?R_Tm}&dhD*a<d}buQVX$(hI%<{dIL_PEu82Te&8M@iSFbiPwgQ'
    'Or7h1e7PKVtMLQjG@e%lOiPVzl7U*$b^D2Usn@8BnPGLpIoSkP-zf13>h;n-HUUg*PjqgUpLcHwk;os;^hJ-qP%i9A^tRZ#f&47Y'
    'A3%2Y0Aa59q<l&0MF>h&NJ0)r>luP<;QpVt3iIUlh$L}Q63j;YBr>S-ka@8mMl}L&T-x^<H`TqqGp+i(Ftmz|BjvwZJMp*=<;w3j'
    'T*IO2!(Nzj*7~rwaATgb_x6|O^ImHzL!P!OFss{-O_Qj2+vI&2FW_b}SkD)kc(oSvf4zNO%;NLu1k3e9eyYb64mQZgG1IfoFG$Yc'
    '33q}^!N`Gf`F<XQdB&_9ZoUTkHLIcKxLnsUbLFh8sEg2}vh&KV!_JiSa($5C_TyX`bjIe{Sx<$#*l%2;^@J18tn<@MciC`Jh^p)+'
    'V>)xG?Rh0c7u7@i?c)Bw9l*Ez&NJhAWFSt;31i+m4_|JL&2`CjBu$c=$<P^fyO6C<{PEe{s<{dP@;)~UtF2?*HQBUP>5A8D|HZiE'
    '`ZmRw(-j$TpJvM-S%iN1`ao-8lry|aBYC|Fmt(D2Hy^DfWgsw{5#!kv$(4S_)lh!xZu%O!-#e8e*=VwJ%xgMEaDxdW);4$6D%EU*'
    'I5IY&#@*-v)!MeLEsxM-#=`Nm&f+AWxrg0^Jk_$*bO{S%)IPp;z#ZHLvL_NRbG^4~xc?7ysTVIF;bo#1*fgW<N!~0G06q&@f4h7?'
    '$SpU)Wq(ZNs-1~hk2m~7O3;ULPMKpQw+@@^VtF_xlMB+xEU0vPpWI{*@P%5>(uRy2#v3D4YGPyB_8qw8Z8$!Blta~SBbGbJoy+60'
    'JYR5=m9BtgL-vCVwX5c?of|LNlwLo!B*vwDqIuX$*@e(L?mI~bDBW-sG`hTG9YW@jJP=YB6vcegAE9muCvqs~Z{c=YrH|55kLP=m'
    'SJ3koY}E&(F0I^aF+<9<tJ*4Ia;RIK+ox#}oZ?y&&1B;d-p6+Z>DuVoO9!r+m7){vlX@a5-cu(o-Iz{YLu@{GFITRn`_SLLy6akV'
    'a~(pyYt-f1{-LhZkrmyI*t&?x!-`cVr|#5qFirJ3bqy`2RMe?lghfcR{RW^8OKP1DD;a2q>cilts+ztmT<iDS>3R)*)W!qLyOweP'
    '=g*?>U>dV<or@~NZZs^IHd%~BopT${-e%Akw^XpWjPf!$j$MRawp#Cbhc*#SPwgw<j#<%YC}@V{;<_a~hVcqO)xEg4<Fk-ho4|5;'
    'oLCtqf2xThXSY_$q-$l}N_adG8s%$F-P-xNo3XqRoF_96aIVk^t;%{6^hOb_cWPFu++w!mpdr<-QsxqtkwUa2N}ZEC@e+;dD8_~p'
    'Y0%k?-Ikd-XolsOD7F~$!y)o-%p@J@tl230K+A?Xr^`jc<inY`runw1x>Lcw4I@MA4tMjyre<e3vSc1}@0y(pu_AxB_WU~DPOk15'
    'J6ny|)jjjx6`M6h%_OmF3M)72VJaJ94*UhmQw^}iS*%8>oj!qxwA+ZE`5Cwf)@rHe)P1hHjydJhI=ceibvWfg^n49|!{@L)Il7+R'
    'x_U-?&6;tRI|7XKzETA9*}he}XM3U5E{EH(h**`}bkF?^X2<$4M0Fy{NFJz!kV@a++H-mMxI|{AIgHL4CR*MK{k~qGS>qZ*+%16u'
    ';AHLF+ZNG9@$B<TbF0Z3oQ5ZvnNF)+Fn+64qeCPvha|j8z}YFSmeky7r_DZnIX-&t5V_u{Ug<rH?3#3E{HOna{mz5d%~+B=?&ZUr'
    'X(ihG8OZe0;l(DDy+)&R&{1Y5a&Vo_NMGta+1S$6TV={n+%>U|ll<fwhr&gqfkP*cV#p>_BtE|yuejL5D4RSjv{WI=GQE3M3?**o'
    '8P<U#!FxCMM~6PPtQ^U<QL!$ZTrts4UlviC0QdVkC1}*jr?Ropkr4`XUl??Ur`>&%@{cWFH`#l5K`$PsbS7LcpgD4eS4O?4T&*KR'
    'u>(juoH3-^FjpLO*`eDuj2jk`!rB6r(yK0w4lg)An{Rm@O;yy*t&ko~k8T(6yUkY8*4Y@5>#qhY5*K;B{O+PzT<>7A94d6B>5)AS'
    'izKMo85W#Ev#r%aX1>Q&*iG?WfzQ)Kt60}Ctqxn-q63u#RV~aGKCy0%Fi(k%3`ZL9a6Oxi;;jm>*p4{$8h$)hsU3y)YK3;m_c<e&'
    'DMh%oZ4WNCetXO|LYYU_=a2iYCrWiX#xmmyU3U{%)_`3)YYLBXwmsi2YCd^I7Y3`&mNmL`7$1W8J10u1^jzqSRbSt5BONs9uv988'
    'Zu{j>n%BI=aVOO1$g}Cq{(l>9)`Kqcd=I}CAC(A(ghfCjs4SwgD5xlU;mVH4;sUO({qM{-`OI%7&y5!?-CcB5ojRwx1Kw|%`~HAJ'
    '-X$|}Vq*sme)K)Aau}%Ng?14b97eq}R-%EM!gX(Kfn4tFPCUmP1e=Y#{o~qqB}J=*%(UL>aF8B<y3bh2_r*(2RI?qCduLd`&aS}|'
    'r_XblsycCtdvC}}E(+Q~jxzs)kbAE@TFj*@{zlq0pX)Fc>VtIEpJd-&1&yYgTwT5M`qu2Bl~1^bZ>X}iuxq7$9|%8%Cd}#4f}o?L'
    'Cp0``=iIld&CY{eM8X7nI}fe3-BvEvhum*I^U-*|wH{unG1j&?V3t~|SJ&YeQT_`RDGJ;UeUW!x$)RsN#PIRZ8_lXVL7EoyKo57c'
    'P*riCF_hG;-@M8T=yIj&I$)s9;+q7Qs%O00pEHu*n-_MWH&J9E6d$FrJ}0k$n4qV@-A(bo_AapWcK!HLHG(PU)@mcl{83SpRugxF'
    'ai1|R_TcQXko#yF`jIJg<9ojz%KN!n%c*n^UUQe-?)1+YotI$DjXs8>lEFwlL07)kdS#o~r1H1Q_23%U6h;v~8tm5pL4v;z1<F@;'
    'AtT5z-Gv*t-y$LsucQ8|9wo_scwlG2BrurU@`kI<qNIPB&qw^uCd1aLHlWWFF(&8lBJRoO)x<b^%~ban1~im6+G2K&uiVn;KBya;'
    'EvR2~zcuc7l%<}EF2d-VOa_(=2rGO<zAo#5(#%CEh~o!U`6a%<`#{nk^I8$y@a|FB$fakBO{U{UYqCSps=n_=bj4zMa}XRy)0HJ6'
    '6UuCamLYTL6q!-s=8jtOd1*1rJ;BLp@qQwhvh}3X#r{#Zv#|DcoFwmvI*jfl_T-)C2k@uLPMC_ycp2vU>d>~5Dq(O~{G3J}S_)X|'
    'xljcJ<0F^Y?>8HL#iAubJY8u=h8q#0;7BP6`ro*ICRMZ9+OQJO2-fBnsgW#0)1r7BKE+wib52Y9{TTUa;e$OMEQB|9^<Kp~&#Rb#'
    'v*j_OKr9`#@9;srsW(#}o(YS>N{<=4B@Fqjp3ODs?VG48!X>f2%<#Tfzd_dEP5KL+nm%TFlB#F<{KZe_Gx;F|aT3Skaq_yvVnwCh'
    'TjAY^6C4iE>%nVGd4e?BIT}BHRlxrhp`w15ql<9xeO4{@MYVQJ>X~5r)H@kq+4}}Ime(@i%#rD;rZ^@u2#4|z(O+6+ELCwocsE`<'
    'b94ICgppfqU)qDiuh<+<u^*o66k!lv%aNY!<wp=bpPh}LBc#2o;aD5g1UiMU!;;`6BYqq22k2tu7=%3cjv|OabE4n5vp=XJcdHI~'
    'ky5$-10X~CNQhE(1AILt^s(Dc-b7pc<seTz-rRW}tkMgRNciF93d_l<Ov~l|_nO^xt(EMrTK3oH8!AXcY`%HABynZ%?)vzC0-rFX'
    'RhEZC%7Sr3ptI4`ogdp%!LN?6s~sR{&^jXPUiOeT>;90ioofe0NpbD)<hYP<S{2Q1C+~OkxU=884(~07A&B{AwCH1~+c1C1>H@W<'
    'cPl`&QAN|a-Z7HndjdAk`ojC`l81_FTC3sO{1;%fx{gti9@HmpYfXy&zIDdOK}kF*113kUE4Wf8hA?&yL1jiU%!CoQ$ggIpt=$rr'
    'je(4GTR=|Lxzftx=??lA6j1-ZDUiv|z6+eI-Q6nO9pwjbZbK_YoxEr__!{b|Ev-$z+kk1$-wYKaNA?|T&Cy=Q@R*E_=0WeU*;o0g'
    '59G}!|C6wKXW4KaG~=q*Wuswn5sWop#7WO$`KoYZY4cbPx8Qp{(#W^y2;HZEXE+vHQystAoO?@H>k>M@xK0+)P28ldL1&Z`pD|^9'
    '{Y_~|;N1bfE#4&aUG{2K9=W(Bt8;52Q+SLv(k{~Cj!HYv#;I~)cZ|4KQjlJ*c88_v($t-*<<0x!Qet?6c<}vO`z|dOicx-E&JX1>'
    'NgIB~{aC{l@rca_%Yf-?mT%ub@xb(=q}Xvset?`}gm~*evZH?2bM7opl&};P&)68FIROP_a?p6Z#^&^JVxqQh$CXtBTdIxaY=ELb'
    'EUhm!#&Ijk=u`H~z*B~ppxIyM-3#zBwLK&!ls*)iw9p*Co=JDgv~7W~R%}`0bgZ|jF3U@c${A#sY{SD6oYNsqzT@HX4Bhvzo2sXz'
    'd^q2~-qV~=_viA44#Qn~T6gdAW&0zVRFEC;ZEtyy8MBmB8ed;4;@Y9>JxabbUr$hSd_Gp*(W&3e%lEPL<&Pk~2506L#jD6Djw0B%'
    'OXE17bBh#sAN7@EszWUXG84>_)usVVv5{Nv^ziKo=#7~1N*Q$$FPdC}@}g!0vz32OBn}#n`i>vjczJHTIvVJ5N!zgf&JiGpP=B(&'
    'O4|4go=@lyqnuQ;N7~~*!TWa|Tgf0&C;OAMXw9mdmR~$<cTl2Fg&WXFk>bSY(HTO6If|vt!(10vCXc(Hwkys(N@=9#0kJxpzdnT$'
    'b|)lGjic-Bn_=hWuhvt0u4L`K+Np1{Q@_%YK5LL+$9v??a?e9ADZuHplJ8GfA`#7cF>@!WmaRDs)$6sZlFTuSiS+f-*-zc1x<&Zf'
    'is^>Yw*GxA{O6^N*L<gLGQ}e*pJlXkxp0Ucbo{N2zR9sZIu0t><7IU*<D&ZGn2nhzhv)MlVl<GbzY`+n=#Ce9<q}VVfKa8h5`jWz'
    '3$%OZvG$VxdU`=^TR@~;d(T}`isSwu`sCE^?l<RZ{rX9IJ94!u=I2qag7d-JKc1jrc~EwYhW0GPr=-b0`01(dA)6s-%5Q|d<%Mbz'
    'hofUC&J#D@z*J4h&NcAsvSd}p;@Jz<UP{GV1oiJxp@06Uwg&tX#!qdES~+*Gzfw0~t`1K*JyF3cVSNF$1#`E7^qMp1AuG@N(G{&$'
    'C%UdIhQNSL789^HKT^PF<9=<`SWz8e4VEinnOoOi#)=hFHalKgpAt_uBd?u=t5MERFpx5gb-8lgI%Q-*kU=>Sx_7G2*4ya7v^WYB'
    'm)v3t=fq%DU)1O#4|TEsMZkD6W|*YAl=vO+4d>SdF#-}~^sP)f>F6w4Tzsf@N{&<r8{)A)bl4GEd)nqzRCdNWmb)i78U#VyY_*H7'
    'ika-L$(=DJ*UkTZ@q+sIc`U1L%AbA6^q+G_+msJYu;b({yPa9}P~U8%by3b6a(mRaJId>3c+f|UI3bYss3Od)yAGe@zC9cQesw40'
    'Td*t6l<j?1lcrfLPsfjnCK$t1aF(;$>7F5X#CgF|In9`>Otam?IrX+2T=m&)C80LG{z&Ryeh@5HuTiy2Z%zi4R*Iq@*Vm=$Yqh;z'
    'MykGoP_uDtyDEFgZZJ2zk4vxBk?DEo;ZM>c{kcXg+m(sk{ei7y_RC)2-um~y?$BKL1NkG~9eVXnZs|hS%9Hb^!J6HH6LrzsH~@)O'
    'wXVW<^HeDn9a;*6`K<K_c96ja)#)Kaz5L~xhY4I}m5MdFj6D-|OQ*P8dK*tn3184K<>Gb;_zsLq;Z>sP<iTsPNQB?k<3xJ5YnleN'
    'TWhx&!LJ-i-xF+r%1xyZuzqysR9sHvd`9L;uX0~Y(nNf)^FCfYcSMhaRVX#M82&=_BZEz#k5D0Jo*U~VdJz`C-<yZ*^F8eW4mLG9'
    ';eEV<z_-xw2jAziw)|#|R^4t1J^Cf|ofceDG@v7F#L7vNF&|+bvn1P@4)V6H(_Iqe58@Z4lZ`#8UZr-l6?2KqoM~4*)`;~3JK`*L'
    'a2Lg5RI2Q$blI}6`&3G(;r3fO*>7aESddyL=91U@+OB*cnk<lzQhIaLo+0aTI~erC8C7Xb$)M7F_{}$VSd^H;zIdf=n|0Dosern>'
    'h9QX3XENV?r?Czu=lI7N*ZttOtrgASzNPow(_+zJ_lsIm>W5<lqDs4lxHnF^IfIB<(0>3&X8yGY0{?Xyw?}$*>_)%aHoUaQ{esqO'
    'G!XjuV|(7NlF+q1>r-KjDhJ?7hIPNKXf?NGVcjb=SU0y=&=>3LHY*K6cRbM3`jglnH`XXpF&OVTo4KAlhBCLNShqsWJKsQkp2qa8'
    'k!py+j~puqMve<sR`vYbm<8|ok~enHUHu`X;zjW5<oYFae7Pu0-7TY-9hBJW7Vqs9G0v$`iK^9a<;L((8tgm%63POwS?dec3(s|W'
    'qj4>6&P##4Kmav;kP1^qII2HlRAqj-@;#<MH5v>4iSn!Wd#ao_C3CQ5JN-At;ryV-U#F~7Y06W*`BSRU;V=zP*s+T}pKp7rL8sEl'
    'x#o8l>2Nva<V+2uBX-rMYCUqPq{Bg9Bzo2Qrp)A@*~#XCJ@>7r?dIJm*v-n#1Ay1sWUy*u{<$-pE_G4SPey4!taYH{jtpsWFzuyX'
    'uzF_qjbO#8H!%QePIOspW(24O?Mg;o1e&~jrM}!)x#P=c5|5#TCn~DjNl9<CIMN@21+Oantd<@peT$Z`NJaPV_GYf~?)Ub_Tb2=)'
    'UY@q;gh6MGU$Rm2TIoyz)UFo}kv4?H2x4@cxa|DQe<|;q5HW%rRn>;oJ)Y#ZxNn?Hw}VtaS5?X4<9BW=-w#a<E-X|HkSXsHMsr1#'
    'uIc{;**}L~O)p;9hk?`j&V>)CJtJ!XpWwG%;_r<Pw!K!^_Z=Q}_IDy4vzO>&ljy!e%0stRUeD@7Dkl%CC;6PfPse$09q1}e&G)YD'
    '_J}eR+$jf^cM<XNrdUO!$K$R|2&rG@lNm-2oT*)L;pcMwll|7dVW^w^-S@EK+S}Xvu9hv$5U<eJWqseeAK`B$v9TrBAfSwDeC0!F'
    '<~F}^wHM=SKE3f=Yi3=_LwB(wnlPKGVg&^z-O!E8p*xTTv<IYk^G)Z<s(br%J$tiV68P(NZ}GPW&5p_gIRh5}!$AS^Ox<_vSP#3^'
    '{O*E;K@D%&gy3ZvU9%Lfp=9=$IP&EY(Jit;4i5kY9mVhi-0m_M9nV*CF}R@(W<xitWMWnHiVt&=_S)?E)A><xXGa=~7bc18jd+3a'
    '1b&N@!)eBS_<&|FN@}fjLbvZ)bw8}=LulV9&v)piI9<?ni#&D@Q0MR-M=!Ja)DCmFI-VC@_pQ&#j6p1<0yU_#aMZ-0UMnb@y&Fk-'
    'v{dh5>gZ%UICJa<EH!;g%bM#&`(2Tt`Sjr@#pIzrP6H-A-Y>Vt5U*wPeywJZdaDa$U9FPYgo$O~r6`Uyr+6&kUe&r)dypWJR#Lm{'
    'UTkf@4IO$~fVbfq>K@U_vqC!<dUeLv=K-jnTaPbUI?UIb?nH~%DA1~xFRhne&*NAEO-d>cl`=zP4u7Z52&L8fwb@Tlt=Rw^stgdi'
    'y0e50?_u}q^NE&{P1&f?L}wz`8_B@H)B5LoWUDU<_4et4H*M>ec(+e7JH9*nkDDjE5*eI{qcgZJcNgOl`j?Q!9_NNuY?dJo^KG3z'
    '5i7FY_foR`=@V)%zffTK;|%lF(@cP7J2{wKT?;0?Ty}%$#R3=Nn@5y3*yrY(a(mAKP42#(N~>Ct-if@BxbWxHH<>@a88|Xv3K_ZY'
    'ug>qJWee-z-Q9^a$5eSPB#o1cl!0Xi)9nC5pO&lMnk!uW&Q3vp`2b&YrSiH#AwO!&(d~9|QSC5QJ^I|Dkk}S`YoUDD`jtvoQOaOu'
    'Sb#E4zr>Q&ETF|^!^T^U@mEl@?smS;6xf;3JWo^;{H`y`_sg5KDg^tYA|jm6KC=!6j3xIZEjxJGBfD=ADwT7UYJYLBrpROhfFxk*'
    '6w82I(R^z@wF@6I*#{Mi!{dsdc8vQV_~}rcgEqG)wSvZDR8-33w)CjfjoZDD^XX_b2u>k`&A|&<hP1`BdOIofxLSZ^3msSY;;XxX'
    'z)gfG2c=YP-0V<W5^lCTy*o^yp_Fk#a+2g?<I!oLHLA&EravgOF=|hKWe|GXc;oZjj4>?BJ_{`8yWo0I+0J%AXbp;U^;yy_LZG@8'
    'viyEaee<y6SJu!sh|9Awn$5nz0<9+<PmI0&(ySAs6nS5_W8EDJU32&CzPY+RIj_5R@)>PTuhQ03D&o9-08;U!2Pr%G2W0=8EYL^k'
    '%=s7Rc!%FrtO-79j}p@+lgb{4u%y9|I-M%Rp)eXI`eC&Av9r1~K4I#r!<F<`(&n7uQbi$fRGTmGCSQ;g{622g#D~IfxMS<%=aE}^'
    ';gDi=K8icmDr`t+Jf@AV*=t^$h+Y(td$?Ooq$#G|hS&6g;l1bHE2kB4fkTG7P(Rf@5}uRlmfZgYt+A34sC*AksGF;cichW|_Cb_&'
    '$B}+8zhdv@Vx2nmLrZuTL*X)VY3_~}b+QYC+VrDG^7^J!fOyzw&k$%Yq_i=a5&*wfZpO6LUpJ1W7&6|6o>*j8qh#I;8d7R)k6|#Q'
    '4IJkjd3;FH;B+n)GSmq5_IWg>vD(4ANzT{<O5+@UsvFY{gj3ft$<y(?8|48)_KE@#oYCk!O~k;5bzV8v_Hm~cJdh+W5iotF+0Tah'
    '>F@h(x*d^kPl+Fk7#NHoMwloT(T<~oPPPt}M=PMj8Pc1#=CF)T7^Y56nDHAJSzF#Om}Pze7F_pq7|THXB^_}97OlS2Y6)l_4O+J^'
    'n`JDA6*sH6Kl6UQy>Xdv;3HwHK2p$2DI)EG6)rUV2oXIj{O<5)T$b}&dCM(l_e-@`Wf69}^?%}$Y%!<Q4mx@DFmCh<gC6QEco?ob'
    'tL}ah%N16gs?BRU00_z~ezmK%N#5aNbbwa~Z;{j^WaMeFWlwylY{J*Jl-bK4Br8Hw>vJI?m1csww-%4yMVYtd=s&^x_a*{<`U=Mb'
    'i1teJN>jkES*k9`G5{ofhCH7Y#*L(@!L)pZ%o5Wdzf+KFiy21v+})%~1X!aZom!$&>1>V^xJrg+x{AB2V;<()Y>d$BP8f%<*!$?S'
    ';q)vZHpNyhwV|>fswh8UTD#*|Z7yb;m0E>%#P9`(`Dv{sCjm#E!yWtL>^Lp(FHjTL%CIso&p4{=-RGZF7Z+2aMpl4(drY_ue}wBr'
    '6s^~?k@t}4WncmW=T+<|{>|q*h2013bSI|YQBC{Wg4Tqf!T6UXPWvz$wx$DPp*5G_WBP6uKU`<_H*CF(WMu@5cE@Zr=#PIjxJu-n'
    'yTWXSs<!X&mzc5N^5+)azTHEvP3~xP$t=ftRsEurOq*%9|Mog6bB)O#A`Xe^@w$}JNU@Y%js~9ZEFknXr+niBFg2;B%}0*cc&_=t'
    'EIP!1obaR%;?!YB!q3O0*^P;npONw6oHYa>@XQqy8LhV5!wYfZstd`iyeCTU<GU2QTAH|c+(eswBN=ve?f6i)&Ttj1x4~j1`{Ars'
    '>s*>3a%xbx3ftA*&WXVG!J9>1Nx5{!HKJ7Y>DKm1_I4HX#x57UpX-`kS!m3=h!->8JsVot902PTJ^&^cwzhc8y{DSaS{|8e5!Ptk'
    'R_ynQh3|CYI$)30b~oScJq(Qr$;Sl9o>e>AsqNuriT#{kC{J4HSm=4GwT4$!7__lv7>c-{vs#3P(kI7hhx;pf$$#(PTHyMiJ^lGi'
    'Hhw`<$1S+O<@Y8dCHC46yo!5XC7ips4qd_=wLYEpBL?@>qIlD#`k_e08xYq)>sX$(eMnwT4&8HUdU%fM1qx^}Il1My-<MA+Dk_}g'
    'y_%hG^zqS^g4fylkcCfxY@3TawWY!{RJ$;ENc7L!V-5*Az2OdzdVHI;6+x<{#Fkm?=771w%Mhug#Sntt5AW%pfNuRg`?6M$^kwDF'
    '#!ce&rsjV6RF_yH9&NYhaoqk@ivAt2(9+Px8pkXH9|F^>fBRRhIelZy;C*XJbrK6l6F@j_o57D7^37xdTYREl9sHpGR;kgmJ`HQV'
    '7OQEqo-5{ZSVz#egQI)E*X~(NSJK+-A!<Ca=?ZDN%h=cV;Dz=U>$VkZ%$^sMg4{#H*XuuS_!~r+Mm`Bgttv%6r;fPaZXN!T$Qy82'
    'D+jUI&9EMR2W9%MOo(U;y~=7~lD+#knoZKpt>#z#`{xSMS?-yY`F``+wB+~wb;=s~qab<%?|C)O&Cm-URNfhTOhyhmml|?)q{r>7'
    '8h$xl2^qK2>sOC<G`m-9EJjdC(LNGc9R^u^RL13xnsr}jH<}8o`F3oSD#=xn#T|G|Ssta|^tK)yl3+JZ^GCK<u&VrcX=bolSrb+K'
    'yu$MG_-NXPmVJ>rX_*oD?m;K08<hSe)2#Phm)C6QR2U(<)j7r%?zZq<50(y$M5wtf^VTw~taq2idIQP+)tBKFfxWr|th%aUySRSt'
    '_;VK^mMNEzFwC#M<!5(Jj_LC+5j$Ba@A_!Cv-Z77uZ8gAGmUP6_CJ33v!~WEcH=GFtR7dgh+dkEoo1mCoBiPCt(7pliFzC0hGeoj'
    'g7fC4#Esk?RC*qdD>h4CJqwt2;0|CyO1J(3OZIyuKgEuBuQ&J|?e{m`>JXL6+yH%3RvZwjd!fIbSFhAA!=SgOC2|WLa;O%5w(DG;'
    '45X-gG=7qioEsFtX2IjM=CA{BP6ZTNN#f)r+-B2}xiQ}e1_Q4>?~rQ9m*P)3G)Hhrk8G%`g)F+ZLV4VriBsi^l*+ds{A>>;9emzZ'
    '2;t1-LEX@|scF6ki_YbJ^o?JxoZu5}3JeL3H}jwOW<ixdXSWe_`cAN_ik8*@Af2A(AsWUfYOttkR`xR7On$}Zo8^B@&}cHt{@OI4'
    'FFOs}j+ra)?DCjF3hx<cn|d~c3zw`nWfns3VX3*<7Wfcuy|Z7?e?PTZmD4+!KkW6z0|<9gx4ZD#(7C!=k59G4o=bfNQ9*3a_%kfZ'
    '1AH?%F@N29#wMd)vS3N#IY09Qy$1OEdTD{tL9G_JhwY|5GKa63c<)Hd#5|Y!O!HZpX$n?nZmUxh^bY~pD6gCF&F9zMX}>qB0V9>$'
    'Z2_OY=r?4>ZthVBd6O(>?<H8Abf(chei+V9c4lAU;ca)%!=*bZED1wcML413uL?L?B~B(*$K#YA7sp;(Sx#%(a4$-TyU5zsk{`V<'
    '8$f!}c>m0m+?AETj*oNem2}-z!|0D@FS72@06LAbb>(%oGyKvrqdqrw#X(0h^?_@U+6+HH?rmGj1J38@Hq$#zQGMDzP>XIosb@HG'
    '(3tD`+}fiK2mKTIe>OUpk<4~GuPOV6$ZD&y+X`EsE|*4bLKH6!THgfm48Ur+hka0D_w(@SFl?Bhu%1Bi(a3ONZg%TdtxQ#FF}f&e'
    ';W;Zdwzk%q-AZjJG>^pKJ9<Ef$nU{B>2TQdm)^VrO%I7H!~xPe_ABkizVmF0awv<|uIuiujPb-?V$JR@w(zSK-B#mS(Tewwf!k(G'
    '^P72$Y+L$ftw3Q18g6F*BbR4;Pc|!jKr{M)j(14tv9gRYE8CuzycLFOM|K$?w-$J*?JxQTBD>TCW-Hb-8*42Ls*9u9$gUH8;JRX5'
    '(}Jc;Y*d@nLi&*mwDQQSm2^__o^Wv{FQx89J3+u9_l`GSs%|B_)WJ{V3yQPt>++^(J^l6*TKee0UYmJw*9O>27V6_>^K(AHXAm#W'
    'QC|PbzI_;tDy^q6iNWi(*8{Xk@nOo49zW{d{$$gq-sq>~_oh!Au+JuL-nY!7*b~d^GH?zBXCD&{u5C~Xq}t=}Sv>&#V%%Iq-1eI!'
    '#_2KcJ~`xsNx-{iQctRSB$`}ik5c-K9fek7a(r&vpPe9^#<BtU>Zea){dyL(w(q35F!Asn7WL8lxLlmRr&<xSX@_Hg4pX^1oq)U('
    '6ypK%5dzAS>aT!7#x~l2+{0v$WAfri1;ufqT9@S-NO!k}a2_9qN?)Ax&yCv<(`B<)p7^`n`M8^|l1xO-%CG7cPk5K-6!Ntcr{S1t'
    'GA<!{N{%(Ox*4^t&b4t}E_&-8kC!##dZ~q_!zfirf0Jr?N1ShXfy-`7<0vx6S3~mcvO8J?mFwvFPvrkmpOMI}vL{uS>0wVkl@FW!'
    'rs<2kH|SyT<OG$Ja&2>(Zl+l0mRcS2A|D%jlVhaohwKjOso2GmSCZ3r?aWMwmt9^XZ&zoBHX+|eGbw`CWvH>)xpK4s!}^3?CGPt0'
    'thSzc+|W(E{QM?)d1PJ^-^a5jhQV(I?J2ozK`3O5<YagVHGSC5y%At)P{a_AsZX}+pC7d!mhO`O3#DqCepKLUxYn3#74`-ezQKXz'
    'PsaqkV^-uoIJ~>Nj;4jda5@_GJhI!$+YQ}nT2!x@0T=VT?kO~0K0O}v>%KTA)aRXt)_RK)ooAW6IZe3{seNj+lodCqwR2Nk+nl9H'
    '6BvRUgg6nA?J8@H>tgj0kxc(FoB!B%8CotOsjA-m<Icd_Yu>2!LH$^tN$c-_-0(LA>O|#kfYgC+zPNB+5jLDQ$Sc<SDol>=P5%|2'
    'YLP8blgAjB2K+#z;|nCQi-}@na+&rwEoe1$EW?{Hz#aGJ&*$<qZH#6_S}D_3S<%2eYJeG*20q!S&N>df-kssiiiy8$|9dZo+qeW?'
    'P!@RRt7wc7J9p%Po0jK18|=pB0d*+WAQpZ<N{N49$jWQ6-q-H^SLL-oR6j%J{%U?iIcN)tT5CS)N26Hg`3jMt7gr7NLXN7-8&$41'
    'ruWkA8TaQ9Zk`ZX{#BQHw@w7xWU`wiEGYDf`gBR*{aZ=v-?7AZqULzx?hnT20akCoC2hew0Qc4T7+=jw-Ie2Z4)dnn0<!I}(%PJ`'
    ')?uW=ck9@CM94BaV9)z&L0pCiJ8JgVwT1<Ks7bd=6j)RL+YiLQ6@fWQ`S-mdbLv|uf7D@T-g>;k$*uQRzkAP^m$NBzddZYsD9L)V'
    '*n?9Wl4_lVV*#i~4R*>)ImX$t_4KCq$B(GWk*d1Do|nW!>$-%7>N<aP*91G0jA#EI=xyJ>4Q8e0O~Cl}IGqf<T@7pZqJo)lJ<fc+'
    'WA=L5<=3=M=@E&9?X3MDtN)H3XjhJK-lm-L?pO-MO5V$ljDsFZf>%en8pbH&j+))>^EO<`cB@PV`<G8zXSi(AmX4c?u36jN4lGq@'
    ';XMxNMkgh7a|eZ+((a2#-B(TRw3Z!t6V~*3LF;welg^vAUit;g;7sP*(-{rs)b+)E=NoD`9!j>=9VL}o3fNgq=j6t{{*T#z_$G8='
    'JD$O}N8HQS^=j8{+{9~(vy%KNbIf&PwEA$py2f^0?*j~bjSFr;EvPO}oRd_#?<B6;ne_ZIr%j&%4=7XatDTR}2ih-Q_eQjhF3$8-'
    'AAw7}V`#f`dAluF(g)ew2+lMGqXCs%_m^pD8V#3@9dv&5e<)@mzSmUY3GjU54xVa4NWEW=Nl^v(02U%W4i>P4K8tFjO76(nXsK_x'
    '&;ILQpQ|zKL+f0q`StWUT+|O!mj^jfK+4G@E`X%y+>-ve@);I9{k`t(Ext{g?_hhNBd6Y!u*<5oy@K|;YidZ-7C>{|cjhlIMi~1c'
    'q>Z^Z;)5;XywR5zNmU4aF4bk-nA!iV>mN2_i2Si{zdK&?CM)617_i3t=19f@oUEX{$1U>+_Cxn^3l1^$yybRVqL7+loc78!l{+wn'
    '^|%Y%wv7?-mOk5!T|Jb}mVdUY)nNa6JeIyxx51J81iVn6Oy`>`TJsJeGd22^W^Y|US0l2s&Cz%>ui|!X5(upPh(urSTe9t3?9ys7'
    'S#Ol1*|+nfA)DLhY?+_XO98i0Xe!;^&KiIxn}tz!cU1zl-T>yQ_xmmA^w&nUBJs`pn0vvr`fabTHGj7PC9}iSL@&TsOX<@&`<L{r'
    'F_#kanVgsQ6rS+K>c+7`$GTPNd!SWOabrv78Ykz^C=YMLDtH-LrA~z#KTA(9KuV1F&$|Apl{xcDC{4s2?m3&t*X{Av|FM@?Xwx*X'
    '1z#lL%F`FQNM7QPQNU?MY>*55?9ot`;u2ttch^SS0xHbU2AhLFQq0A+gS>F^1%C|j1$c`|sQsL}0^>n%tN#K$?1i`bWxG&c)x46='
    'rpxO&)^=hi^fHT1f!j3vFe-gX4vfJZqgI>vkJW#JLn}3>0rPIiLishE^`%i>CO7RL5rUZp;y$A7<uRs)yQfj7@3c^>DVuG>40IM{'
    'g`~6_<*VMYmSrF~Mn9E`X(bc4_N>K-gFr9dY$(+JA<c&oZ|L3AqRdBd6-3)~aX<D_c_{AIlFP#TRCt=J^?D!G&tCWFMt++CMovNH'
    'cVYIH7Jr%D_%{+i9|X0he<V!x9@F*ZJwBh)93)rch29zbF#NI-_vI(z?#}bw!M2rsaBrL5vuh9jGuYp2094k>P$tA*-sznRJ<as*'
    '_E4|m@SC6N{K-o5&U@^0fw<S=rZGOcgUJuPR01gdGuj{AdJDpKdf0dq?a@raNp{D%@_U?q*)ut}?53>|Qfs2PE#?>;8;~M2XIY1U'
    '$C&|y^>kiIYug1d9@A2POdN)sv$;ixrYwsk$vR}BG{7VBEaK(|4xlGYD=V&5`^ShsNe=fG_U_O-HL>%zGH73EV5jbOR%4p%k!&mb'
    '^F^qAu6W@z#jCmLG}3&!+e7f6HvJ-}l{H4+$a~tEdP)hn!(;}&y!4?T@NxZ>cl(v~(|sCHdRM4K+O26UQHSS$jQEogKrWB{-6y7)'
    'BmNVBYFd8IjcYfz->T$KHsc>3crNker%7<lONKGXS=-8@wZ9nu8SHN-?am)L45if$>^ir0_o2n5qqrZyxgM_{R*^KOyu1g<AA=H='
    '%c}=`$J=9fKGtIOuhH;-$4{rt_ZF{rY1n3#N6_nW|9R%`870HYy5_3dl%NYdz5eeI9RIhs<>@}T{oLC&`7$r8yB(*wu7}KP^(Mv*'
    '_y2bJ;~RO@Jy$wnclp|VoBQ_t`IKcqgXYanj*r#c{in;Hm5h(|ZEHn`ZD5BmLHU0tMfiUfXx&>m#ml9a2jht4<Ns~qVE=ya*XGLp'
    'r}^)`(P{I49{=-p&;9Gv*YDOpfBkuj5WQV6i2Ogj{#aX)fX08C|DNOlPAh-4qyM()e}<y}p85YaV*h`Qe`fpN$piYIxsv@~t;oM;'
    'a=8ER^Z9>w-d@x'
)

def require(condition, message):
    if not condition:
        raise ValueError(message)


def magnitude(a):
    """Python int; safe even when a contains the most negative signed integer."""
    return max(abs(int(a.min(initial=0))), abs(int(a.max(initial=0))))


def exact_geometry():
    pts = sorted((x, y) for x in range(-2, 3) for y in range(-2, 3) if abs(x+y) <= 2)
    require(len(pts) == N and N < 30, "mask width")
    group = []
    for flip in (False, True):
        img = [(y, x) if flip else (x, y) for x, y in pts]
        for _ in range(6):
            group.append(tuple(pts.index(p) for p in img))
            img = [(-y, x+y) for x, y in img]
    ids = tuple(range(N))
    require(all(tuple(sorted(g)) == ids for g in group) and len(set(group)) == 12,
            "invalid site permutations")
    table = [[group.index(tuple(g[j] for j in h)) for h in group] for g in group]
    require(group[0] == ids, "identity")
    for i, j in itertools.product(range(12), repeat=2):
        h, p = divmod(i, 6)
        t, q = divmod(j, 6)
        require(table[i][j] == 6*(h^t) + (p+(-1)**h*q) % 6, "dihedral relations")
    return pts, group, table


def canonical(edges):
    return tuple(sorted(tuple(sorted(e)) for e in edges))


def key_of(pts, term):
    if not term:
        return ()
    x, y = min(pts[i] for edge in term for i in edge)
    return canonical([[(pts[i][0]-x, pts[i][1]-y) for i in edge] for edge in term])


def transform(term, g):
    return canonical([(g[i], g[j]) for i, j in term])


def operator(pts, group, data):
    """Return a list of disjoint-swap words and integer weights for D(h-a')."""
    den = data["denominator"]
    require(type(den) is int and den > 0, "denominator")
    D = 24*den
    c = {}
    constant = Fraction(0)
    for raw, num in data["terms"]:
        t = canonical(raw)
        sites = [i for e in t for i in e]
        require(type(num) is int and 1 <= len(t) <= 3 and all(len(e) == 2 for e in t)
                and all(type(i) is int and 0 <= i < N for i in sites)
                and len(set(sites)) == len(sites), "non-disjoint or invalid swaps")
        orb = {transform(t, g) for g in group}
        require(len(orb) and not any(v in c for v in orb), "duplicate orbit")
        w = Fraction(num, den*len(orb))
        for v in orb:
            c[v] = w/2 if len(v) == 1 else w
            if len(v) == 1:
                constant -= w/4
    c[()] = constant
    require(all(c.get(transform(t, g)) == w for t, w in c.items() for g in group),
            "Hamiltonian fails spatial invariance")
    # Expand every swap as 2 S.S + I/2, including the empty word.
    sums = defaultdict(Fraction)
    for t, w in c.items():
        for m in range(len(t)+1):
            for sub in itertools.combinations(t, m):
                sums[key_of(pts, sub)] += w*Fraction(2**m, 2**(len(t)-m))
    target = {(((0, 0), e),): Fraction(1) for e in ((0, 1), (1, 0), (1, -1))}
    require({k: v for k, v in sums.items() if v} == target, "translate identity")
    # The half-turn taking A to B is the local inversion followed by (1,0).
    # Check the translated operator at the word level in global coordinates.
    plus = [(x+1,y) for x,y in pts]
    other = [(1-x,-y) for x,y in pts]
    require(len(set(pts)|set(plus)) == 24 and set(plus)==set(other), "translated patch")
    def placement(points):
        return {canonical([(points[i],points[j]) for i,j in word]):w for word,w in c.items()}
    require(placement(plus) == placement(other), "translated coefficients")
    for word in c:
        require(key_of(pts,word) == key_of(plus,word), "translated pattern")
    mean = defaultdict(Fraction)
    for points in (pts,other):
        for t,w in c.items():
            for m in range(len(t)+1):
                for sub in itertools.combinations(t,m):
                    mean[key_of(points,sub)] += w*Fraction(2**m,2**(len(t)-m+1))
    require({k:w for k,w in mean.items() if w} == target, "two-centre translate identity")
    a = Fraction(CUTOFF)
    numerator = math.ceil(D*a)
    require(Fraction(numerator, D) >= a, "endpoint rounding")
    c[()] -= Fraction(numerator, D)
    integers = [w*D for w in c.values()]
    require(all(w.denominator == 1 for w in integers), "operator scaling")
    weights = [int(w) for w in integers]
    require(2*sum(map(abs, weights)) < F53, "folded accumulation bound")
    return list(c), np.array(weights, dtype=np.float64), D, numerator


def group_algebra(table):
    """All products below are in Z[D6], with the 12 site permutations as basis."""
    unit = [int(j == 0) for j in range(12)]
    def mul(a, b):
        out = [0]*12
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[table[i][j]] += x*y
        return out
    def star(a):
        return [a[row.index(0)] for row in table]
    def times(k, a):
        return [k*x for x in a]
    def difference(a, b):
        return [x-y for x, y in zip(a, b)]
    def basis(j):
        return [int(i == j) for i in range(12)]
    rows = {}
    total = [0]*12
    atom = []
    for wave, par in LABELS:
        if par:
            q = [((-1 if wave else 1)**j)*(par if h else 1) for h in range(2) for j in range(6)]
        else:
            cos2 = (2, 1, -1, -2, -1, 1) if wave == 1 else (2, -1, -1, 2, -1, -1)
            q = list(cos2)*2
        require(star(q) == q and mul(q, q) == times(12, q), "row projector")
        # Determine the folding coefficients by exact group-ring multiplication.
        qr = mul(q, basis(1))
        folding = []
        for j in range(12):
            col = mul(q, basis(j))
            matches = [(u, v) for u in (-1, 0, 1) for v in ((0,) if par else (-1, 0, 1))
                       if col == [u*x+v*y for x, y in zip(q, qr)]]
            require(len(matches) == 1, "ambiguous group fold")
            folding.append(matches[0])
        atoms = [q]
        if not par:
            # (R-R^-1) provides the other row of the real representation.
            intertwiner = mul(difference(basis(1), basis(5)), q)
            require(mul(star(intertwiner), intertwiner) == times(36, q), "row isometry")
            prod = mul(intertwiner, star(intertwiner))
            require(all(x % 36 == 0 for x in prod), "second row")
            atoms.append([x//36 for x in prod])
        for e in atoms:
            require(star(e) == e and mul(e, e) == times(12, e), "projector algebra")
            require(all(mul(e, f) == [0]*12 for f in atom), "overlapping rows")
            total = [x+y for x, y in zip(total, e)]
            atom.append(e)
        rows[wave, par] = (q, folding)
    require(total == times(12, unit), "incomplete spatial decomposition")
    return rows


def fixed_counts(g):
    seen = set()
    coeff = [1]+[0]*N
    for i in range(N):
        length = 0
        while i not in seen:
            seen.add(i)
            length += 1
            i = g[i]
        if length:
            for j in range(N, length-1, -1):
                coeff[j] += coeff[j-length]
    return coeff


def ranks(group, rows, k):
    counts = [fixed_counts(g) for g in group]
    out = {}
    for label, (q, _) in rows.items():
        tr = sum(x*(v[k]-(v[k-1] if k else 0)) for x, v in zip(q, counts))
        require(tr >= 0 and tr % 12 == 0, "row trace")
        out[label] = tr//12
    require(sum(r*(1 if label[1] else 2) for label, r in out.items()) ==
            math.comb(N, k)-(math.comb(N, k-1) if k else 0), "highest-weight dimension")
    return out


def johnson(k):
    """Verify the exact orthogonal projector using its distance kernel."""
    den = math.lcm(*(math.comb(N-k, j) for j in range(k+1)))
    f = [(-1)**j*(den//math.comb(N-k, j)) for j in range(k+1)]
    fac = Fraction(N-2*k+1, (N-k+1)*den)
    for j in range(k):
        require((j+1)*f[j]+(N-k-j)*f[j+1] == 0, "raising recurrence")
    for d in range(k+1):
        square = 0
        sizes = (k-d, d, d, N-k-d)
        for u, v, w in itertools.product(*(range(s+1) for s in sizes[:3])):
            t = k-u-v-w
            if 0 <= t <= sizes[3]:
                count = math.prod(math.comb(s, x) for s, x in zip(sizes, (u, v, w, t)))
                square += count*f[k-u-v]*f[k-u-w]
        require(fac*square == f[d], "highest-weight idempotence")
    require(fac*math.comb(N, k)*f[0] == math.comb(N, k)-(math.comb(N, k-1) if k else 0),
            "highest-weight trace")
    return f


def image(masks, g):
    out = np.zeros_like(masks)
    for i, j in enumerate(g):
        out |= ((masks >> i) & 1) << j
    return out


def orbit_data(k, group):
    allm = np.arange(1 << N, dtype=np.int32)
    masks = allm[np.bitwise_count(allm) == k]
    low = masks.copy()
    for g in group:
        np.minimum(low, image(masks, g), out=low)
    reps = masks[masks == low]
    which = np.full(1 << N, -1, dtype=np.int32)
    elem = np.full(1 << N, -1, dtype=np.int8)
    ids = np.arange(len(reps), dtype=np.int32)
    for j, g in enumerate(group):
        z = image(reps, g)
        which[z] = ids
        elem[z] = j
    require(np.all(which[masks] >= 0), "orbit coverage")
    return reps, which, elem


def folded_rows(seed, pool_size, reps, which, elem, folding, terms, weights):
    """Sparse rows taking a projector on the representative pool to (h-a') times it."""
    edges = list(itertools.combinations(range(N), 2))
    ids = np.array([[edges.index(e) for e in t]+[len(edges)]*(3-len(t)) for t in terms])
    cf = np.array(folding, dtype=np.int32)
    pieces = []
    # Bin indices consist of a local row and a pool column. Weights have been
    # checked against an absolute sum before conversion to binary64.
    require(96*pool_size < (1 << 31) and len(terms)*96 < (1 << 31), "bin dimensions")
    for first in range(0, len(seed), 96):
        m = seed[first:first+96]
        flips = np.array([(((m >> i) ^ (m >> j)) & 1)*((1 << i)|(1 << j))
                          for i, j in edges]+[np.zeros_like(m)])
        z = m ^ flips[ids[:, 0]] ^ flips[ids[:, 1]] ^ flips[ids[:, 2]]
        off = np.arange(len(m), dtype=np.int32)*pool_size
        bins = which[z] + off
        g = elem[z]
        require(int(g.min()) >= 0, "action escaped the sector")
        row = None
        for col in range(1 if pool_size == len(reps) else 2):
            bins_col = bins + col*len(reps)
            vals = weights[:, None]*cf[g, col]
            added = np.bincount(bins_col.ravel(), weights=vals.ravel(),
                                minlength=len(m)*pool_size).reshape(len(m), pool_size)
            if row is None:
                row = added
            else:
                row += added
        for v in row:
            idx = np.flatnonzero(v)
            pieces.append((idx, v[idx]))
    return pieces


def kernel_tile(mask,pool,q,group,lut):
    images = [image(mask, g) for g in group]
    kernel = np.empty((len(pool), len(mask)), dtype=np.float64)
    for a in range(0, len(pool), 128):
        part = pool[a:a+128, None]
        val = np.zeros((len(part), len(mask)), dtype=np.int32)
        for coef, m in zip(q, images):
            val += coef*lut[np.bitwise_count(part & ~m)]
        kernel[a:a+len(part)] = val
    return kernel


def assemble(k, group, row_info, orbit, f, selector, rank, terms, weights, want_mass):
    q, folding = row_info
    reps, which, elem = orbit
    pool = reps if all(v == 0 for _, v in folding) else np.concatenate((reps, image(reps, group[1])))
    candidates = np.unique(pool)
    buf = base64.b85decode(selector)
    require(len(buf) == (len(candidates)+7)//8, "selection length")
    bits = np.unpackbits(np.frombuffer(buf, dtype=np.uint8))
    require(not np.any(bits[len(candidates):]), "nonzero selection padding")
    seed = candidates[bits[:len(candidates)].astype(bool)]
    require(len(seed) == rank, "incorrect basis size")
    rr = folded_rows(seed, len(pool), reps, which, elem, folding, terms, weights)
    kb = sum(map(abs, q))*max(map(abs, f))
    require(kb < (1 << 31), "kernel int32 bound")
    # abs(row) sums are exact binary64 integer sums by the earlier fold bound.
    bound = max(int(np.sum(np.abs(v))) for _, v in rr)*kb
    require(bound < F53, "assembly dot-product bound")
    lut = np.array(f, dtype=np.int32)
    mat = np.empty((rank, rank), dtype=np.int64)
    if want_mass:
        ids = {int(z):i for i,z in enumerate(pool)}
        loc = [ids[int(z)] for z in seed]
        M = np.empty((rank,rank),np.int32)
    else:
        M = None
    for j in range(0, rank, 384):
        mask = seed[j:j+384]
        kernel = kernel_tile(mask,pool,q,group,lut)
        if want_mass:
            M[:,j:j+len(mask)] = kernel[loc]
        for i, (idx, v) in enumerate(rr):
            mat[i, j:j+len(mask)] = v @ kernel[idx]
    require(np.array_equal(mat, mat.T), "asymmetric integer congruence")
    return mat, M, seed, pool


GRID = 58


def scaled_floor(a, power):
    """Exact floor of an integer array times a signed power of two."""
    if power < 0:
        require(-power < 63, "right shift width")
        return a >> (-power)
    require(power < 63 and (magnitude(a) << power) < I64, "left shift overflow")
    return a << power


def witness_limbs(z, radix, precision):
    """Split a strip of quantized, exactly integral doubles into signed limbs."""
    rest = z.astype(np.int64)
    B = 1 << radix
    limbs = []
    for _ in range(1 if precision == 40 else 2):
        require(magnitude(rest)+B < I64, "limb carry")
        low = ((rest+B//2) & (B-1))-B//2
        rest = (rest-low) >> radix
        limbs.append(low.astype(np.float64))
    limbs.append(rest.astype(np.float64))
    if precision == 40:
        require(magnitude(limbs[0])+magnitude(limbs[1]) < F53, "sum of limbs")
        limbs.append(limbs[0]+limbs[1])
    return limbs


def verify_factor(J, s, Z, precision):
    r = len(J)
    radix = 20 if precision == 40 else 16
    # Each term floor is less than one grid unit below its exact value.
    parts = 3 if precision == 40 else 9
    guard = parts+1
    row_abs = [0]*r
    diagonal = [0]*r
    tile = 384
    for i in range(0, r, tile):
        a = slice(i, min(i+tile, r))
        require(not np.any(Z[a, a.stop:]), "nonzero omitted witness tail")
        left = witness_limbs(Z[a, :a.stop], radix, precision)
        left_bound = max(magnitude(x) for x in left)
        for j in range(i, r, tile):
            b = slice(j, min(j+tile, r))
            right = left if i == j else witness_limbs(Z[b, :a.stop], radix, precision)
            right_bound = max(magnitude(x) for x in right)
            require(a.stop*left_bound*right_bound < F53, "witness dot-product bound")
            residual = scaled_floor(J[a,b], GRID-s)
            def dot(u, v):
                return (left[u] @ right[v].T).astype(np.int64)
            def subtract(product, shift):
                value = scaled_floor(product, shift)
                require(magnitude(residual)+magnitude(value) < I64, "residual subtraction")
                np.subtract(residual, value, out=residual)
            if precision == 40:
                low2 = dot(0, 0)
                high2 = dot(1, 1)
                # Three integer dot products, each strictly below 2^53.
                require(3*F53 < I64, "Karatsuba subtraction")
                cross = dot(2, 2)-high2-low2
                subtract(high2, GRID-2*precision+2*radix)
                subtract(cross, GRID-2*precision+radix)
                subtract(low2, GRID-2*precision)
            else:
                for u, v in itertools.product(range(3), repeat=2):
                    subtract(dot(u, v), GRID-2*precision+radix*(u+v))
            require(tile*magnitude(residual) < I64, "absolute row sum overflow")
            absolute = np.abs(residual)
            for t, value in enumerate(np.sum(absolute, axis=1)):
                row_abs[i+t] += int(value)
            if i != j:
                for t, value in enumerate(np.sum(absolute, axis=0)):
                    row_abs[j+t] += int(value)
            else:
                diagonal[i:a.stop] = map(int, np.diag(residual))
    return min(2*d-t-r*guard for d, t in zip(diagonal, row_abs))


def cholesky_proposal(J, s, gap):
    """Construct a witness in one dense buffer; all other buffers are strips."""
    L = J.astype(np.float64)
    np.ldexp(L, -s, out=L)
    L[np.diag_indices_from(L)] -= gap
    for i in range(0, len(J), 160):
        j = min(i+160, len(J))
        part = L[i:j, i:j]
        diagonal = np.linalg.cholesky(part - L[i:j, :i] @ L[i:j, :i].T)
        part[:] = diagonal
        if j < len(J):
            below = L[j:, i:j]
            rhs = below - L[j:, :i] @ L[i:j, :i].T
            below[:] = np.linalg.solve(diagonal, rhs.T).T
            L[i:j, j:] = 0
    return L


def positive(J):
    require(len(J) and magnitude(J) < I64, "congruence integer range")
    s = magnitude(J).bit_length()+3
    last = ""
    for gap, precision in ((2.0**-30, 40), (2.0**-37, 46), (2.0**-40, 46)):
        try:
            L = cholesky_proposal(J, s, gap)
        except np.linalg.LinAlgError:
            last = "Cholesky failed"
            continue
        np.ldexp(L, precision, out=L)
        np.rint(L, out=L)
        require(np.isfinite(L).all() and -F53 < L.min() and L.max() < F53, "witness integer range")
        slack = verify_factor(J, s, L, precision)
        del L
        if slack > 0:
            return slack, precision
        last = f"nonpositive exact residual margin {slack}"
    raise ArithmeticError(last)


def peak_mib():
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == "darwin" else 1024)




def triangular_setup(L):
    blocks=[]
    for i in range(0,len(L),160):
        j = min(i+160,len(L))
        sl = slice(i,j)
        d=np.linalg.cholesky(L[sl,sl]-L[sl,:i]@L[sl,:i].T)
        inv=np.linalg.inv(d)
        if j<len(L):
            lower=L[j:,sl]
            lower[:]=(lower-L[j:,:i]@L[sl,:i].T)@inv.T
        blocks.append((sl,inv))
    return blocks


def triangular_apply(L,blocks,B):
    for sl,inv in blocks:
        i=sl.start
        B[sl]=inv@(B[sl]-L[sl,:i]@B[:i])
    for sl,inv in reversed(blocks):
        j=sl.stop
        B[sl]=inv.T@(B[sl]-L[j:,sl].T@B[j:])
    return B


def generate_coefficients(J,M,S,D,b,roots,pad):
    # Floating proposal only. Cholesky below the requested roots and
    # Rayleigh-Ritz on a short block inverse Krylov space.
    n = len(roots)
    r = len(J)
    scale = float(Fraction(D)/S)
    def mass_times(Q):
        out = np.empty_like(Q)
        for i in range(0,r,192):
            out[i:i+192] = (M[i:i+192].astype(np.float64) @ Q)*scale
        return out

    sig = min(roots)-.0015
    L=np.empty_like(J,dtype=np.float64)
    for i in range(0,r,128):
        L[i:i+128]=J[i:i+128]/float(S)+((b-sig)*scale)*M[i:i+128]
    blocks=triangular_setup(L)
    Q=np.linalg.qr(np.random.default_rng(591203).normal(size=(r,min(r,n+9))))[0]
    old=Q
    for step in range(16):
        if step>=2 or len(Q.T)==r:
            GQ=mass_times(Q)
            little=Q.T@GQ
            inv=np.linalg.inv(np.linalg.cholesky((little+little.T)*.5))
            HQ=np.empty_like(Q)
            for i in range(0,r,256):
                HQ[i:i+256]=J[i:i+256].astype(np.float64)@Q/float(S)
            hh=inv@(Q.T@HQ)@inv.T
            e,U=np.linalg.eigh((hh+hh.T)*.5)
            e = e[:n]+b
            V = inv.T@U[:,:n]
            diff=np.max(abs(e-roots))
            if diff<3e-11:
                coef=(Q@V)*np.sqrt((D*D/float(S))*(b+pad-e))
                powers=np.floor(np.log2(8191/np.max(abs(coef),axis=0))).astype(int).tolist()
                coef=np.rint(np.ldexp(coef,powers))
                require(np.isfinite(coef).all() and magnitude(coef)<(1<<14), "proposed wave coefficients")
                return powers,coef
        width=min(old.shape[1],r-Q.shape[1])
        require(width>0, "Krylov roots mismatch")
        Y=triangular_apply(L,blocks,mass_times(old[:,:width]))
        for _ in range(2):
            Y-=Q@(Q.T@Y)
            Y=np.linalg.qr(Y,mode='reduced')[0]
        Q = np.column_stack((Q,Y))
        old = Y
    raise ArithmeticError("wave solver did not converge")


def independent_waves(coeff):
    """Full column rank modulo a prime implies full rank over the rationals."""
    prime = 65521
    require(all(prime % j for j in range(2,math.isqrt(prime)+1)), "rank modulus")
    require(prime**2+prime < I64, "modular elimination range")
    A = coeff.astype(np.int64) % prime
    for j in range(A.shape[1]):
        choices = np.flatnonzero(A[j:,j])
        require(len(choices)>0, "dependent wave columns modulo prime")
        i = j+int(choices[0])
        A[[i,j]] = A[[j,i]]
        factor = (A[j+1:,j]*pow(int(A[j,j]),-1,prime)) % prime
        A[j+1:,j:] = (A[j+1:,j:] - factor[:,None]*A[j,j:]) % prime


def unfold(pool, orbit, folding, masks):
    reps, which, elem = orbit
    cf = np.array(folding, dtype=np.int64)
    g = elem[masks]
    idx = which[masks]
    require(np.all(idx >= 0) and np.all(g >= 0)
            and magnitude(cf) <= 1 and 2*magnitude(pool) < I64, "wave unfolding")
    out = cf[g,0,None]*pool[idx]
    if len(pool) > len(reps):
        out += cf[g,1,None]*pool[idx+len(reps)]
    return out


def corrected(J, sampled, powers):
    """Add a rigorous integer lower approximation to the projected frame Gram."""
    # Prove a lower integer matrix for the exact corrected congruence.
    if len(powers):
        extra = max(0, min(12, 51-magnitude(J).bit_length()))
        require(magnitude(J) << extra < I64, "local scaling")
        J <<= extra
        for vec,p in zip(sampled.T,powers):
            require(magnitude(vec)**2 < I64, "local Gram product")
            for i in range(0,len(J),160):
                row = slice(i,i+160)
                G = scaled_floor(vec[row,None]*vec[None,:], extra-2*p)
                require(magnitude(J[row])+magnitude(G) < I64, "local Gram sum")
                J[row] += G
        guard = len(J)*len(powers)
        require(magnitude(J)+guard < I64, "local Gram diagonal")
        J[np.diag_indices_from(J)] -= guard
    return J


def round_wave(raw, power, norm2):
    # raw / (2^power sqrt(norm2)) rounded to WGRID bits, with error
    # strictly below 2 grid units. isqrt operates on an exact rational floor.
    m = magnitude(raw)
    h = m.bit_length()+1
    scale2 = Fraction(2)**(2*(WGRID-power+h))/norm2
    mult = math.isqrt(scale2.numerator//scale2.denominator)
    require(h < 63 and m*mult < I64 and mult < I64, "wave quantization")
    val = np.sign(raw)*((np.abs(raw)*mult) >> h)
    require(magnitude(val) < (1 << 31), "wave storage")
    return val.astype(np.int32)


def spin_masks(n):
    allm = np.arange(1 << n, dtype=np.int32)
    pop = np.bitwise_count(allm)
    return [allm[pop == k] for k in range(n//2+1)]


def ladders(raw, powers, S, k, rowsign, masks, parts):
    for j in range(k, 10):
        if j >= 5:
            norm2 = S*rowsign*math.comb(N-2*k,j-k)
            parts[j].append(np.column_stack([round_wave(v,p,norm2) for v,p in zip(raw.T,powers)]))
        if j == 9:
            return
        src, dst = masks[j:j+2]
        lookup = np.full(1 << N, -1, np.int32)
        lookup[src] = np.arange(len(src),dtype=np.int32)
        lower = np.zeros((len(dst),len(powers)),dtype=np.int64)
        require((j+1)*magnitude(raw) < I64, "lowering overflow")
        for i in range(N):
            hits = (dst & (1 << i)) != 0
            idx = lookup[dst[hits] ^ (1 << i)]
            require(np.all(idx >= 0), "lowering index")
            lower[hits] += raw[idx]
        step = j+1-k
        require(np.all(lower % step == 0), "divided power")
        raw = lower//step


def local(data, waves):
    """Certify every primary block, then extend the same frame by isometries."""
    pts, group, table = exact_geometry()
    terms, weights, D, bnum = operator(pts,group,data)
    rows = group_algebra(table)
    total = count = 0
    masks = spin_masks(N)
    parts = {j:[] for j in (5,6,7,8,9)}
    expected = {j:0 for j in parts}
    for k in reversed(range(10)):
        orbit = orbit_data(k,group)
        f = johnson(k)
        S = Fraction(12*D*(20-k)*f[0],20-2*k)
        for label,r in ranks(group,rows,k).items():
            if not r:
                continue
            key = f"k{k}_wave{label[0]}_par{label[1]}"
            roots = waves.get(key,[])
            powers = []
            J,M,seed,pool_masks = assemble(k,group,rows[label],orbit,f,data["pivots"][key],r,terms,weights,bool(roots))
            if roots:
                for j in expected:
                    if j >= k:
                        expected[j] += len(roots)*(1 if label[1] else 2)
                powers,coef = generate_coefficients(J,M,S,D,bnum/D,np.array(roots),PAD)
                independent_waves(coef)
                del M
                kb = sum(map(abs,rows[label][0]))*max(map(abs,f))
                require(r*kb*magnitude(coef) < F53, "wave assembly dot bound")
                full = np.zeros((len(pool_masks),len(powers)))
                for i in range(0,r,384):
                    tile = kernel_tile(seed[i:i+384],pool_masks,rows[label][0],group,np.array(f,np.int32))
                    full += tile@coef[i:i+384]
                del tile
                pool = full.astype(np.int64)
                del full
                corrected(J,unfold(pool,orbit,rows[label][1],seed),powers)
                raw = unfold(pool,orbit,rows[label][1],masks[k])
                # Rotate both carrier rows so the pair-axis reflection is diagonal.
                rot = np.searchsorted(masks[k],image(masks[k],group[5]))
                raw = raw[rot]
                ladders(raw,powers,S,k,1,masks,parts)
                if label[1] == 0:
                    idx1 = np.searchsorted(masks[k],image(masks[k],group[5]))
                    idx2 = np.searchsorted(masks[k],image(masks[k],group[1]))
                    require(2*magnitude(raw) < I64, "row partner")
                    ladders(raw[idx1]-raw[idx2],powers,S,k,3,masks,parts)
                del raw, pool
            slack,precision = positive(J)
            del J
            total += r*(1 if label[1] else 2)*(N-2*k+1)
            count += 1
            print(f"{key} rank={r} waves={len(powers)} slack={slack} t={time.monotonic()-START:.1f}s rss={peak_mib():.1f}",file=sys.stderr,flush=True)
    require(total == 1 << N and count == len(data["pivots"]), "incomplete local space")
    frames = {}
    for j in expected:
        frames[j] = np.column_stack(parts.pop(j)) if expected[j] else np.empty((len(masks[j]),0),np.int32)
        require(frames[j].shape == (math.comb(N,j),expected[j]), "magnetic frame coverage")
    return pts, masks, frames, Fraction(bnum,D)


def embed(mask, ids):
    out = np.zeros_like(mask)
    for j,i in enumerate(ids):
        out |= ((mask >> j)&1) << i
    return out


def overlap(pts, masks, frames):
    """Cross Grams for the first 16 exterior masks and their spin reversals."""
    flip = lambda p:(1-p[0],-p[1])
    wing = [i for i,p in enumerate(pts) if flip(p) not in pts]
    shared = [i for i in range(N) if i not in wing]
    perm = [pts.index(flip(pts[i])) for i in shared]
    require(len(wing)==5 and set(shared)==set(perm) and all(flip(flip(p))==p for p in pts), "union geometry")
    wm = embed(np.arange(32,dtype=np.int32),wing)
    qs = np.arange(1<<14,dtype=np.int32)
    qq,ff = embed(qs,shared),embed(qs,perm)
    bits = np.bitwise_count(qs)
    diagonal = {}
    for k,V in frames.items():
        require(len(V)*magnitude(V)**2 < I64, "frame norm accumulation")
        sq = np.einsum('ij,ij->j',V,V,dtype=np.int64)
        require(np.all(sq < F53), "frame Gram absolute dot bound")
        U = V.astype(np.float64)
        diagonal[k] = (U.T @ U).astype(np.int64)
        del U
    states = {}
    for k in frames:
        states[k] = (masks[k],frames[k],diagonal[k])
        states[N-k] = ((2**N-1)-masks[k][::-1],frames[k][::-1],diagonal[k])
    sectors = [states[12-r.bit_count()] for r in range(32)]
    cols = [x.shape[1] for _,x,_ in sectors]
    require(len(np.unique(qq))==len(qq)
            and len(np.unique(ff))==len(ff), "shared embeddings injective")
    require(cols[:16]==cols[:15:-1], "spin flip dimension")
    cuts = np.r_[0,np.cumsum(cols[:16])]
    half = int(cuts[-1])
    require(2*half == sum(cols) and sum(len(ms) for ms,_,_ in sectors)==math.comb(24,12), "middle sector decomposition")
    A,B = [np.empty((half,half), dtype=np.int64) for _ in range(2)]
    blocks = []
    for r in range(16):
        ms,V,D = sectors[r]
        row = slice(cuts[r],cuts[r+1])
        blocks.append((row,D))
        for s0 in range(r+1):
            col = slice(cuts[s0],cuts[s0+1])
            for s,C in [(s0,A),(31-s0,B)]:
                mt,U,_ = sectors[s]
                use = bits == 12-r.bit_count()-s.bit_count()
                left = np.searchsorted(ms,wm[s]|qq[use])
                right = np.searchsorted(mt,wm[r]|ff[use])
                require(np.array_equal(ms[left],wm[s]|qq[use]) and np.array_equal(mt[right],wm[r]|ff[use]), "shared mask index")
                sub = (V[left].astype(np.float64).T @ U[right].astype(np.float64)).astype(np.int64)
                if r == s0:
                    require(np.array_equal(sub,sub.T), "overlap diagonal symmetry")
                C[row,col] = sub
                C[col,row] = sub.T
    require(max(magnitude(x) for x in (A,B)) < F53, "overlap sum range")
    return blocks,A,B,cols


# Approximate spectral guides for the proposal only.
ROOTS = {'k5_wave3_par-1': [-0.5573479077352035],
 'k6_wave0_par-1': [-0.5704411071956803],
 'k6_wave0_par1': [-0.5754672980049742, -0.5564408374226757, -0.5537400437658698],
 'k6_wave1_par0': [-0.5690681110205518, -0.5458760170123275, -0.5445697897305856],
 'k6_wave2_par0': [-0.5624600447915131, -0.5552510134113445, -0.5490201371095517],
 'k6_wave3_par-1': [-0.5693367944441514],
 'k6_wave3_par1': [-0.5527807139791509],
 'k7_wave0_par-1': [-0.5721906555177426, -0.5675088136267601, -0.5600181580574893, -0.5493559284034683,
                    -0.5471549395057483],
 'k7_wave0_par1': [-0.5742740209922828, -0.5685248123825665, -0.5602080451779415, -0.5591778524875902,
                   -0.5513816869793915, -0.5507559568337255],
 'k7_wave1_par0': [-0.5753878497579766, -0.5691414348540578, -0.5649705603527673, -0.5643869726290044,
                   -0.5633770794874388, -0.5591861378803287, -0.5560833176199698, -0.5540571120730304,
                   -0.551857666987516, -0.5494214915989928, -0.5459921135434816],
 'k7_wave2_par0': [-0.5741348522227471, -0.570921044453885, -0.567595462055799, -0.5659651306179806,
                   -0.5634287034716088, -0.560526987556546, -0.5556085979009927, -0.5548441254096367,
                   -0.5526796836494307, -0.5489577363646337, -0.5463805329634582],
 'k7_wave3_par-1': [-0.5747066472067779, -0.5693995496032548, -0.5661117462115145, -0.5582877669882328,
                    -0.5547201247195576, -0.5503482720205515],
 'k7_wave3_par1': [-0.5733662831963674, -0.5662680994904568, -0.5587931549659413, -0.5542798479044508,
                   -0.5463973222828566, -0.544201254659366],
 'k8_wave0_par-1': [-0.5736883752632369, -0.5701315310069137, -0.5675169144739475, -0.561849797297366,
                    -0.5595004595404699, -0.5553551925804556, -0.5514902781516384, -0.5508797619865566,
                    -0.5461464948617601, -0.5446587974612221],
 'k8_wave0_par1': [-0.5745332046485834, -0.5741506473464093, -0.5705270099210634, -0.5696819754015191,
                   -0.5643964909969595, -0.5604966105329753, -0.5589944151983707, -0.5552380479433083,
                   -0.5542835603296652, -0.549107658120201, -0.5487200279414929, -0.5479657087402972],
 'k8_wave1_par0': [-0.5757199257582523, -0.5732192496394622, -0.5710818407148407, -0.5685090734578381,
                   -0.5665212545926385, -0.5643226865130343, -0.5630532347684378, -0.562220474314497,
                   -0.5604785440272199, -0.5592025925211945, -0.5582573109184527, -0.5562781528210863,
                   -0.5551951666214627, -0.5547583109189836, -0.5526056886922546, -0.5515849624396157,
                   -0.5507141619913762, -0.5504090007749822, -0.5485826409787051, -0.5465618150605683,
                   -0.5445675799488832],
 'k8_wave2_par0': [-0.5758011418485202, -0.5738082705113847, -0.5716954434827833, -0.5707646149356528,
                   -0.5682981820996693, -0.5670057874131555, -0.5656987210690797, -0.5625600417243017,
                   -0.561737554337309, -0.5604633123490119, -0.5593878518904027, -0.5587049707318464,
                   -0.5569848439437868, -0.5554520964641025, -0.5543507883228653, -0.5531436534761545,
                   -0.5523498401016106, -0.5503690751849323, -0.5493413830788287, -0.548258093666747,
                   -0.5478931765585152, -0.5468857197538552, -0.544277470364951],
 'k8_wave3_par-1': [-0.573503404625365, -0.568846462509571, -0.5672816066736699, -0.5628761697983475,
                    -0.5617057171397178, -0.5569538774027106, -0.5539625506518138, -0.5532769083044676,
                    -0.5502389937541429, -0.5489284993867464],
 'k8_wave3_par1': [-0.5756578253334395, -0.5708781002068011, -0.5673819220898724, -0.5628201720048047,
                   -0.5596119048455658, -0.5562839106597203, -0.5544149470607479, -0.5516641082559263,
                   -0.5494910598004655],
 'k9_wave0_par-1': [-0.5745833027676134, -0.5685136243714201, -0.5672508001032645, -0.5600579158482089,
                    -0.5571727109844293, -0.5522959097539749, -0.5498973318207937, -0.5480407848009647],
 'k9_wave0_par1': [-0.5742976437070327, -0.5698877281936067, -0.5684081133505412, -0.563953561636351,
                   -0.5594361421042003, -0.5578406306141329, -0.5558135824706592, -0.5526170363795664,
                   -0.5499792160562851, -0.5455906748162677],
 'k9_wave1_par0': [-0.575398064966034, -0.5734177744226534, -0.5706729054668749, -0.5681541425366153,
                   -0.5647313026070544, -0.5627776234779827, -0.5620453738280623, -0.561082531505134,
                   -0.5603167252701089, -0.5595659711438973, -0.5556565921982368, -0.5528802049539923,
                   -0.5519846129862075, -0.5508672907471978, -0.550638070199611, -0.5487804154040541,
                   -0.5472050777303606, -0.5451500034987504, -0.5444225842194391],
 'k9_wave2_par0': [-0.5755006238726336, -0.5710953729128347, -0.5687709666089502, -0.5668794936241273,
                   -0.5644836298796686, -0.5640524183110585, -0.5634151581366483, -0.561177031378046,
                   -0.5604326831175926, -0.5568443064599453, -0.5563004200756354, -0.554452514129233,
                   -0.5519114369111735, -0.5516629264645471, -0.5503441671631809, -0.5488756728665304,
                   -0.5478652157711059, -0.5467023021024999, -0.5451960850587304],
 'k9_wave3_par-1': [-0.5737675258896796, -0.5712394400402903, -0.5680435283498213, -0.5639498046549863,
                    -0.5604705994446372, -0.5556817419323743, -0.5549342341542017, -0.5501461873907977,
                    -0.5490112324022602, -0.5474902534265714, -0.5463925387369636],
 'k9_wave3_par1': [-0.5743908086187871, -0.5714091502642101, -0.5669931573751116, -0.5638128506647753,
                   -0.5559766963352666, -0.5534800767098838, -0.5513731475829957, -0.5482502840293574,
                   -0.5454667192805346]}
PAD = .000020
GRAM_CAP = '0.057915'

def reflection_action(pts,masks,frames,cols):
    axis = lambda p:(p[0]+p[1],-p[1])
    halfturn = lambda p:(1-p[0],-p[1])
    wing = [p for p in pts if halfturn(p) not in pts]
    require(all(axis(axis(p))==p for p in pts), "axis isometry")
    require(all(axis(halfturn(p)) == halfturn(axis(p)) for p in pts), "pair reflections")
    site = [pts.index(axis(p)) for p in pts]
    ext = [wing.index(axis(p)) for p in wing]
    wingmap = image(np.arange(32,dtype=np.int32),ext)
    parity = {}
    for k,V in frames.items():
        m = masks[k]
        idx = np.searchsorted(m,image(m,site))
        even = np.ones(V.shape[1],dtype=bool)
        odd = even.copy()
        for i in range(0,len(m),256):
            block = V[i:i+256]
            other = V[idx[i:i+256]]
            even &= np.all(block == other,axis=0)
            odd &= np.all(block == -other,axis=0)
        require(np.all(even | odd), "frame reflection parity")
        parity[k] = np.where(even,1,-1)
    cuts = np.r_[0,np.cumsum(cols[:16])]
    perm = []
    signs = {1:[], -1:[]}
    for r in range(16):
        j = int(wingmap[r])
        reflected = min(j,31-j)
        k = min(12-r.bit_count(),7+r.bit_count())
        require(cols[r] == cols[reflected] == len(parity[k]), "column reflection dimension")
        perm.extend(range(cuts[reflected],cuts[reflected+1]))
        for flag in signs:
            signs[flag].extend(parity[k]*(flag if j>=16 else 1))
    perm = np.array(perm,dtype=np.int32)
    require(np.array_equal(perm[perm],np.arange(len(perm))), "column reflection permutation")
    for flag in signs:
        signs[flag] = np.array(signs[flag],dtype=np.int64)
        require(np.all(signs[flag]*signs[flag][perm] == 1), "signed involution")
    return perm,signs


def split_positive(G,perm,sign,flip,exchange):
    """Verify commutation, then check both eigenspaces of the signed involution."""
    n=len(G)
    ids=np.arange(n)
    require(4*magnitude(G)<I64,"spatial congruence range")
    for i in range(0,n,96):
        sl=slice(i,i+96)
        require(np.array_equal(G[np.ix_(perm[sl],perm)],G[sl]*sign[sl,None]*sign), "spatial Gram invariance")
    total=0
    for parity in [1,-1]:
        rep=ids[(ids<perm) | ((ids==perm)&(sign==parity))]
        twin=perm[rep]
        pair=twin!=rep
        factor=parity*sign[rep]*pair
        J=np.empty((len(rep),len(rep)),dtype=np.int64)
        for i in range(0,len(rep),128):
            sl=slice(i,i+128)
            u=rep[sl]
            J[sl]=(1+pair[sl,None])*(G[np.ix_(u,rep)]+G[np.ix_(u,twin)]*factor)
        require(np.array_equal(J,J.T), "spatial congruence symmetry")
        slack,_=positive(J)
        total+=len(rep)
        print(f"Gram flip={flip} exchange={exchange} axis={parity} order={len(rep)} exact_slack={slack}",file=sys.stderr)
    require(total==n, "incomplete reflection split")


def ceiling_sqrt(q, grid):
    n = math.isqrt((q.numerator << (2*grid))//q.denominator)
    return Fraction(n + int(n*n*q.denominator < (q.numerator << (2*grid))), 1 << grid)


def finish(pts, masks, Y, b, gram_cap):
    blocks,A,B,cols = overlap(pts,masks,Y)
    # One copy per exterior mask is a direct sum, so take max over local
    # Frobenius errors, not a sum over all 32 masks. Two copies cost sqrt(2).
    err2 = Fraction(8*max(V.size for V in Y.values()),1 << (2*WGRID))
    capgrid = math.floor(gram_cap*(1 << (2*WGRID)))
    cap = Fraction(capgrid,1 << (2*WGRID))
    perms, signs = reflection_action(pts,masks,Y,cols)
    Y.clear()
    # Reuse the cross-Gram buffers for the even and odd reversal sectors.
    require(4*F53 + abs(capgrid) < I64, "Gram panel arithmetic")
    A += B
    B *= 2
    np.subtract(A,B,out=B)
    for flip,G in ((1,A),(-1,B)):
        for exchange in (1,-1):
            G *= -exchange
            for row,D in blocks:
                require(magnitude(D)<F53, "direct Gram range")
                G[row,row] -= D
            require(magnitude(G)+abs(capgrid) < I64, "Gram diagonal shift")
            G[np.diag_indices_from(G)] += capgrid
            split_positive(G,perms,signs[flip],flip,exchange)
            G[np.diag_indices_from(G)] -= capgrid
            for row,D in blocks:
                G[row,row] += D
            G *= -exchange
    mu = (ceiling_sqrt(cap,40)+ceiling_sqrt(err2,40))**2
    bound = b-mu/2
    require(Fraction(LOWER) <= bound, "claimed endpoint exceeds verified bound")
    print(f"b={b} local columns={cols} rounded Gram cap={cap} error squared={err2} mu={mu} lower={bound}",file=sys.stderr)
    return bound


# ---- three-hexagon step (tri.py) ----
UNIT = 56
SECTORS = (13, 12, 10)          # sector 11 is the bit complement of sector 13


class Ctx:
    def __init__(self, fut, pts, masks, frames, log):
        self.fut, self.pts, self.log = fut, pts, log
        self.require, self.magnitude, self.image, self.embed = fut.require, fut.magnitude, fut.image, fut.embed
        self.I64, self.F53 = fut.I64, fut.F53
        require = self.require
        NS = self.NS = len(pts)
        require(NS == 19, "patch size")
        self.frames, self.masks = frames, masks
        halfturn = lambda p: (1 - p[0], -p[1])
        axis = lambda p: (p[0] + p[1], -p[1])
        self.wing = [i for i, p in enumerate(pts) if halfturn(p) not in pts]
        self.shared = [i for i in range(NS) if i not in self.wing]
        self.perm14 = [pts.index(halfturn(pts[i])) for i in self.shared]
        require(len(self.wing) == 5 and set(self.shared) == set(self.perm14), "union geometry")
        self.wm = self.embed(np.arange(32, dtype=np.int32), self.wing)
        qs = np.arange(1 << 14, dtype=np.int32)
        self.qq, self.ff = self.embed(qs, self.shared), self.embed(qs, self.perm14)
        self.bits = np.bitwise_count(qs)
        self.site_axis = [pts.index(axis(p)) for p in pts]
        wpts = [pts[i] for i in self.wing]
        require(all(axis(axis(p)) == p for p in pts) and all(axis(halfturn(p)) == halfturn(axis(p)) for p in pts),
                "pair reflections")
        self.wingmap = self.image(np.arange(32, dtype=np.int32), [wpts.index(axis(p)) for p in wpts])
        allm = np.arange(1 << NS, dtype=np.int64)
        pc = np.bitwise_count(allm)
        self.rank19 = np.empty(1 << NS, dtype=np.int32)
        for k in range(NS + 1):
            sel = np.nonzero(pc == k)[0]
            self.rank19[sel] = np.arange(len(sel), dtype=np.int32)
        del allm, pc
        for k, m in masks.items():
            require(np.array_equal(self.rank19[m], np.arange(len(m))), "sorted level masks")
        self.diag = {}
        for k, V in frames.items():
            require(len(V) * self.magnitude(V) ** 2 < self.I64, "frame norm accumulation")
            sq = np.einsum("ij,ij->j", V, V, dtype=np.int64)
            require(np.all(sq < self.F53), "frame Gram absolute dot bound")
            U = V.astype(np.float64)
            self.diag[k] = (U.T @ U).astype(np.int64)
            del U
        self.nm = {k: V.shape[0] * V.shape[1] for k, V in frames.items()}
        self.parity = {}
        for k in frames:
            m, V = masks[k], frames[k]
            idx = np.searchsorted(m, self.image(m, self.site_axis))
            require(np.array_equal(m[idx], self.image(m, self.site_axis)), "reflected mask index")
            even = np.ones(V.shape[1], dtype=bool); odd = even.copy()
            for i in range(0, len(m), 256):
                blk = V[i:i + 256]; oth = V[idx[i:i + 256]]
                even &= np.all(blk == oth, axis=0); odd &= np.all(blk == -oth, axis=0)
            require(np.all(even | odd), "frame reflection parity")
            self.parity[k] = np.where(even, 1, -1)

    def level(self, k):
        """(sorted masks, frame, diagonal Gram, primary level) at local level k; levels above 9 by bit complement."""
        NS = self.NS
        if k in self.frames:
            return self.masks[k], self.frames[k], self.diag[k], k
        j = NS - k
        self.require(j in self.frames, "frame level")
        return (2 ** NS - 1) - self.masks[j][::-1], self.frames[j][::-1], self.diag[j], j

    def layout(self, N):
        """Pair-sector layout: exterior mask u (B minus A, wing coordinates) then the sorted local level."""
        sec = [self.level(N - u.bit_count()) for u in range(32)]
        cols = [x[1].shape[1] for x in sec]
        cuts = np.r_[0, np.cumsum(cols)]
        rows = [len(x[0]) for x in sec]
        off = np.r_[0, np.cumsum(rows)]
        self.require(off[-1] == math.comb(24, N), "sector decomposition")
        return sec, cuts, off


def deflate(ctx, N, tau_int, TAU, pad):
    """Integer proof of K <= tau I + Gp Gp^T on every symmetry block of pair sector N. Returns the kept data."""
    require, magnitude, I64, F53 = ctx.require, ctx.magnitude, ctx.I64, ctx.F53
    t0 = time.monotonic()
    sec, cuts, off = ctx.layout(N)
    n = int(cuts[-1])
    C = np.zeros((n, n), dtype=np.int64)
    for r in range(32):
        ms, V, _, _ = sec[r]
        row = slice(cuts[r], cuts[r + 1])
        for s in range(r + 1):
            mt, U, _, _ = sec[s]
            use = ctx.bits == N - r.bit_count() - s.bit_count()
            if not use.any():
                continue
            left = np.searchsorted(ms, ctx.wm[s] | ctx.qq[use])
            right = np.searchsorted(mt, ctx.wm[r] | ctx.ff[use])
            require(np.array_equal(ms[left], ctx.wm[s] | ctx.qq[use]) and np.array_equal(mt[right], ctx.wm[r] | ctx.ff[use]),
                    "shared mask index")
            sub = (V[left].astype(np.float64).T @ U[right].astype(np.float64)).astype(np.int64)
            if r == s:
                require(np.array_equal(sub, sub.T), "overlap diagonal symmetry")
            col = slice(cuts[s], cuts[s + 1])
            C[row, col] = sub
            C[col, row] = sub.T
    require(magnitude(C) < F53, "overlap sum range")
    perm, sign = [], []
    for r in range(32):
        j = int(ctx.wingmap[r])
        k = sec[r][3]
        require(cuts[r + 1] - cuts[r] == cuts[j + 1] - cuts[j] == len(ctx.parity[k]), "column reflection dimension")
        perm.extend(range(cuts[j], cuts[j + 1]))
        sign.extend(ctx.parity[k])
    perm = np.array(perm, dtype=np.int64); sign = np.array(sign, dtype=np.int64)
    require(np.array_equal(perm[perm], np.arange(n)) and np.all(sign * sign[perm] == 1), "signed involution")
    blocks = []
    G = C
    ids = np.arange(n)
    for exchange in (1, -1):
        if exchange == -1:
            G *= -1
        for r in range(32):
            row = slice(cuts[r], cuts[r + 1])
            G[row, row] += sec[r][2]
        for i in range(0, n, 96):
            sl = slice(i, i + 96)
            require(np.array_equal(G[np.ix_(perm[sl], perm)], G[sl] * sign[sl, None] * sign), "spatial Gram invariance")
        for par in (1, -1):
            rep = ids[(ids < perm) | ((ids == perm) & (sign == par))]
            twin = perm[rep]
            pair = twin != rep
            factor = par * sign[rep] * pair
            KJ = np.empty((len(rep), len(rep)), dtype=np.int64)
            for i in range(0, len(rep), 128):
                sl = slice(i, i + 128)
                u = rep[sl]
                KJ[sl] = (1 + pair[sl, None]) * (G[np.ix_(u, rep)] + G[np.ix_(u, twin)] * factor)
            require(np.array_equal(KJ, KJ.T), "spatial congruence symmetry")
            N2 = (1 + pair).astype(np.int64)
            isq = 1 / np.sqrt(N2.astype(np.float64))
            Mf = KJ.astype(np.float64)
            Mf *= isq[:, None]; Mf *= isq[None, :]; Mf *= 2.0 ** -UNIT
            sig, w = np.linalg.eigh(Mf)
            del Mf
            keep = sig > float(TAU)
            below = sig[~keep]
            eps = sig[keep] - float(TAU) + pad
            Gp = np.rint(w[:, keep] * isq[:, None] * np.sqrt(eps)[None, :] * 2.0 ** 28).astype(np.int64)
            del w
            nk = Gp.shape[1]
            H = Gp * N2[:, None]
            require(nk * magnitude(H) ** 2 < I64, "low-rank product range")
            if nk and nk * magnitude(H) ** 2 < F53:
                Hf = H.astype(np.float64)
                low = (Hf @ Hf.T).astype(np.int64)
                del Hf
            else:
                low = H @ H.T
            J = KJ
            np.negative(J, out=J)
            J += low
            J[np.diag_indices_from(J)] += tau_int * N2
            del KJ, low
            require(magnitude(J) < I64, "deflated congruence range")
            slack, prec = ctx.fut.positive(J)
            del J
            require(len(rep) * 2 * magnitude(Gp) ** 2 < I64, "kept Gram range")
            Finv = Gp.T @ (Gp * N2[:, None])
            Finv[np.diag_indices_from(Finv)] += tau_int
            x = np.zeros((n, nk), dtype=np.int64)
            x[rep] = Gp
            x[twin[pair]] = (par * sign[rep[pair]])[:, None] * Gp[pair]
            blocks.append({"exchange": exchange, "axis": par, "order": len(rep), "kept": nk, "x": x, "Finv": Finv, "w2": 2,
                           "sig": sig[keep], "top": float(sig[-1]), "discarded_max": float(below.max()),
                           "slack": int(slack), "precision": prec})
            ctx.log(f"sector {N} exchange {exchange:+d} axis {par:+d}: order {len(rep)}, kept {nk}, "
                    f"top {sig[-1]:.10f}, largest discarded {below.max():.10f}, exact slack {slack}, "
                    f"peak {ctx.fut.peak_mib():.0f} MiB")
        for r in range(32):
            row = slice(cuts[r], cuts[r + 1])
            G[row, row] -= sec[r][2]
    del C, G
    require(sum(b["order"] for b in blocks) == 2 * n, "incomplete symmetry split")
    ctx.log(f"sector {N}: {sum(b['kept'] for b in blocks)} kept modes certified in {time.monotonic()-t0:.1f}s")
    return blocks


def deflate12(ctx, tau_int, TAU, pad):
    """Sector 12 with futurum-dev's reversal split: their overlap() and reflection_action() give the half-space
    blocks D + e (C00 + f C01) and the signed axis permutation; each block gets the same integer test."""
    require, magnitude, I64, F53, fut = ctx.require, ctx.magnitude, ctx.I64, ctx.F53, ctx.fut
    t0 = time.monotonic()
    blks, A, B, cols = fut.overlap(ctx.pts, ctx.masks, ctx.frames)
    perm, signs = fut.reflection_action(ctx.pts, ctx.masks, ctx.frames, cols)
    sec, cuts, off = ctx.layout(12)
    h = int(np.sum(cols[:16]))
    require(2 * h == int(cuts[-1]) and list(cols[:16]) == [cuts[r + 1] - cuts[r] for r in range(16)], "half layout")
    A += B
    B *= 2
    np.subtract(A, B, out=B)          # A = C00 + C01 (f = +1), B = C00 - C01 (f = -1)
    ids = np.arange(h)
    out = []
    for f, G in ((1, A), (-1, B)):
        sign = signs[f]
        for exchange in (1, -1):
            if exchange == -1:
                G *= -1
            for row, D in blks:
                G[row, row] += D
            for i in range(0, h, 96):
                sl = slice(i, i + 96)
                require(np.array_equal(G[np.ix_(perm[sl], perm)], G[sl] * sign[sl, None] * sign), "spatial Gram invariance")
            for par in (1, -1):
                rep = ids[(ids < perm) | ((ids == perm) & (sign == par))]
                twin = perm[rep]
                pair = twin != rep
                factor = par * sign[rep] * pair
                KJ = np.empty((len(rep), len(rep)), dtype=np.int64)
                for i in range(0, len(rep), 128):
                    sl = slice(i, i + 128)
                    u = rep[sl]
                    KJ[sl] = (1 + pair[sl, None]) * (G[np.ix_(u, rep)] + G[np.ix_(u, twin)] * factor)
                require(np.array_equal(KJ, KJ.T), "spatial congruence symmetry")
                N2 = (1 + pair).astype(np.int64)
                isq = 1 / np.sqrt(N2.astype(np.float64))
                Mf = KJ.astype(np.float64)
                Mf *= isq[:, None]; Mf *= isq[None, :]; Mf *= 2.0 ** -UNIT
                sig, w = np.linalg.eigh(Mf)
                del Mf
                keep = sig > float(TAU)
                below = sig[~keep]
                eps = sig[keep] - float(TAU) + pad
                Gp = np.rint(w[:, keep] * isq[:, None] * np.sqrt(eps)[None, :] * 2.0 ** 28).astype(np.int64)
                del w
                nk = Gp.shape[1]
                H = Gp * N2[:, None]
                require(nk * magnitude(H) ** 2 < I64, "low-rank product range")
                if nk and nk * magnitude(H) ** 2 < F53:
                    Hf = H.astype(np.float64)
                    low = (Hf @ Hf.T).astype(np.int64)
                    del Hf
                else:
                    low = H @ H.T
                J = KJ
                np.negative(J, out=J)
                J += low
                J[np.diag_indices_from(J)] += tau_int * N2
                del KJ, low
                require(magnitude(J) < I64, "deflated congruence range")
                slack, prec = fut.positive(J)
                del J
                require(len(rep) * 2 * magnitude(Gp) ** 2 < I64, "kept Gram range")
                Finv = Gp.T @ (Gp * N2[:, None])
                Finv[np.diag_indices_from(Finv)] += tau_int
                y = np.zeros((h, nk), dtype=np.int64)
                y[rep] = Gp
                y[twin[pair]] = (par * sign[rep[pair]])[:, None] * Gp[pair]
                x = np.zeros((int(cuts[-1]), nk), dtype=np.int64)
                for r in range(16):
                    x[cuts[r]:cuts[r + 1]] = y[cuts[r]:cuts[r + 1]]
                    x[cuts[31 - r]:cuts[32 - r]] = f * y[cuts[r]:cuts[r + 1]]
                out.append({"exchange": exchange, "flip": f, "axis": par, "order": len(rep), "kept": nk, "x": x,
                            "Finv": Finv, "w2": 4, "sig": sig[keep], "top": float(sig[-1]),
                            "discarded_max": float(below.max()), "slack": int(slack), "precision": prec})
                ctx.log(f"sector 12 flip {f:+d} exchange {exchange:+d} axis {par:+d}: order {len(rep)}, kept {nk}, "
                        f"top {sig[-1]:.10f}, largest discarded {below.max():.10f}, exact slack {slack}, "
                        f"peak {fut.peak_mib():.0f} MiB")
            for row, D in blks:
                G[row, row] -= D
            if exchange == -1:
                G *= -1
    del A, B
    require(sum(b["order"] for b in out) == 2 * int(cuts[-1]), "incomplete symmetry split")
    ctx.log(f"sector 12: {sum(b['kept'] for b in out)} kept modes certified in {time.monotonic()-t0:.1f}s")
    return out


def exact_dot(A32, X):
    """Exact integer product of an int32 frame block with an int64 coefficient block (two radix-2^12 limbs)."""
    lo = ((X + 2048) & 4095) - 2048
    hi = (X - lo) >> 12
    return ((A32 @ hi.astype(np.float64)).astype(np.int64) << 12) + (A32 @ lo.astype(np.float64)).astype(np.int64)


def modes(ctx, N, blocks):
    """Kept pair modes of sector N, Zt = Y x + e (RY) x, computed exactly in integers and stored as float32.

    Every row is computed exactly. The pair symmetries g (half-turn R, axis reflection L and, in sector 12, spin
    reversal C) permute the rows, and each kept mode has a sign s_g with Zt(g t) = s_g Zt(t). Only the first row of
    each orbit is stored; every other row t is checked to round to exactly s_g times the stored row.
    Returns (store, S, cmap, gsel): float32 row t of Zt is S[gsel[t]] * store[cmap[t]]."""
    require, magnitude = ctx.require, ctx.magnitude
    sec, cuts, off = ctx.layout(N)
    X = np.concatenate([b["x"] for b in blocks], axis=1)
    e = np.concatenate([np.full(b["kept"], b["exchange"], dtype=np.int64) for b in blocks])
    r = X.shape[1]
    require(magnitude(X) < (1 << 24), "kept coefficient range")
    for k in {x[3] for x in sec}:
        require(ctx.frames[k].shape[1] * magnitude(ctx.frames[k]) * (1 << 12) < ctx.F53, "mode dot bound")
        require(ctx.frames[k].shape[1] * magnitude(ctx.frames[k]) * magnitude(X) < (1 << 61), "mode value bound")
    dim = int(off[-1])

    def halfturn(u, mc):
        """R t for rows t = (u, mc): u' = wing bits of m, m' = (u on the wing) | (shared bits moved by the half-turn)."""
        up = np.zeros(len(mc), dtype=np.int64)
        for j, i in enumerate(ctx.wing):
            up |= ((mc >> i) & 1) << j
        q = np.zeros(len(mc), dtype=np.int64)
        for j, i in enumerate(ctx.shared):
            q |= ((mc >> i) & 1) << j
        return up, ctx.wm[u] | ctx.ff[q]

    full = (1 << ctx.NS) - 1
    actions = [("half-turn", halfturn, e),
               ("axis", lambda u, mc: (np.full(len(mc), int(ctx.wingmap[u])), ctx.image(mc, ctx.site_axis)),
                np.concatenate([np.full(b["kept"], b["axis"], dtype=np.int64) for b in blocks]))]
    if N == 12:
        actions.append(("reversal", lambda u, mc: (np.full(len(mc), 31 - u), full ^ mc),
                        np.concatenate([np.full(b["kept"], b["flip"], dtype=np.int64) for b in blocks])))
    t_all = np.arange(dim, dtype=np.int64)
    gens = []
    for name, act, sg in actions:
        g = np.empty(dim, dtype=np.int64)
        for u in range(32):
            ms = sec[u][0]
            if not len(ms):
                continue
            up, mp = act(u, ms.astype(np.int64))
            for v in np.unique(up):
                sel = np.nonzero(up == v)[0]
                idx = ctx.rank19[mp[sel]]
                require(np.array_equal(sec[v][0][idx], mp[sel]), f"{name} mask index")
                g[off[u] + sel] = off[v] + idx
        require(np.array_equal(g[g], t_all), f"{name} involution")
        gens.append((g, sg))
    for i in range(len(gens)):
        for j in range(i):
            require(np.array_equal(gens[i][0][gens[j][0]], gens[j][0][gens[i][0]]), "commuting pair symmetries")
    # orbit representative = smallest index; gsel = the group element taking the representative to t
    cidx = t_all.copy()
    gsel = np.zeros(dim, dtype=np.int8)
    S = np.ones((1 << len(gens), r), dtype=np.int64)
    for code in range(1, 1 << len(gens)):
        m = t_all
        for j, (g, sg) in enumerate(gens):
            if code >> j & 1:
                m = g[m]
                S[code] *= sg
        better = m < cidx
        cidx[better] = m[better]
        gsel[better] = code
        del m, better
    canon = cidx == t_all
    require(np.all(canon[cidx]), "orbit representatives")
    hidx = np.cumsum(canon) - 1
    cmap = hidx[cidx]
    del cidx, hidx, t_all
    S32 = S.astype(np.float32)
    out = np.empty((int(canon.sum()), r), dtype=np.float32)
    CH = 8192
    for u in range(32):
        ms, V, _, _ = sec[u]
        if not len(ms):
            continue
        Xu = X[cuts[u]:cuts[u + 1]]
        for c0 in range(0, len(ms), CH):
            mc = ms[c0:c0 + CH].astype(np.int64)
            direct = exact_dot(V[c0:c0 + CH].astype(np.float64), Xu)
            up, mp = halfturn(u, mc)
            rot = np.empty_like(direct)
            for v in np.unique(up):
                sel = np.nonzero(up == v)[0]
                mv, W, _, _ = sec[v]
                idx = ctx.rank19[mp[sel]]
                require(np.array_equal(mv[idx], mp[sel]), "half-turn mask index")
                rot[sel] = exact_dot(W[idx].astype(np.float64), X[cuts[v]:cuts[v + 1]])
            z = direct + rot * e[None, :]
            require(magnitude(z) < (1 << 62), "mode range")
            zf = (z.astype(np.float64) * 2.0 ** -UNIT).astype(np.float32)
            t = off[u] + c0 + np.arange(len(mc))
            cn = canon[t]
            out[cmap[t[cn]]] = zf[cn]
            nc = t[~cn]
            require(np.array_equal(zf[~cn], out[cmap[nc]] * S32[gsel[nc]]), "orbit row")
    return out, S.astype(np.float64), cmap, gsel


def rows(Z, S, cmap, gsel, idx):
    """Float32 rows idx of Zt, as float64, from the orbit store (exact: a sign per mode)."""
    A = Z[cmap[idx]].astype(np.float64)
    A *= S[gsel[idx]]
    return A


def rho_tables(ctx):
    """27-site union, spectator sites and the maps from 27-site masks to pair-sector layout indices."""
    pts = ctx.pts
    P0 = list(pts)
    P1 = [(x + 1, y) for x, y in pts]
    P2 = [(x, y + 1) for x, y in pts]
    rot = lambda p: (-p[1], p[0] + p[1])
    rho = lambda p: (lambda q: (q[0] + 1, q[1]))(rot(rot(p)))
    U27 = sorted(set(P0) | set(P1) | set(P2))
    ctx.require(len(U27) == 27 and sorted(map(rho, U27)) == U27, "rotation of the 27-site union")
    ctx.require(sorted(map(rho, P0)) == sorted(P1) and sorted(map(rho, P1)) == sorted(P2), "rotation of the hexagons")
    g = {p: i for i, p in enumerate(U27)}
    halfturn = lambda p: (1 - p[0], -p[1])
    A_sites = [g[p] for p in P0]
    ext_sites = [g[halfturn(pts[i])] for i in ctx.wing]       # B minus A in wing coordinates
    ctx.require(all(halfturn(pts[i]) in P1 and halfturn(pts[i]) not in P0 for i in ctx.wing), "exterior sites")
    S0 = sorted(set(P2) - set(P0) - set(P1))
    spec = [g[p] for p in S0]
    rspec = [g[rho(p)] for p in S0]                           # rho(S0): where rho^-1 x has the S0 bits
    A_rho = [g[rho(p)] for p in P0]
    ext_rho = [g[rho(halfturn(pts[i]))] for i in ctx.wing]
    free = [i for i in range(27) if i not in spec and i not in rspec]
    ctx.require(len(spec) == 3 and len(set(spec) | set(rspec)) == 6 and len(free) == 21, "spectator sites")
    return {"A": A_sites, "ext": ext_sites, "spec": spec, "rspec": rspec, "A_rho": A_rho, "ext_rho": ext_rho,
            "free": free}


def extract(x, sites):
    out = np.zeros(len(x), dtype=np.int64)
    for j, i in enumerate(sites):
        out |= ((x >> i) & 1) << j
    return out


def place(v, sites):
    out = np.zeros(len(v), dtype=np.int64)
    for j, i in enumerate(sites):
        out |= ((v >> j) & 1) << i
    return out


def tri_gram(ctx, store, rcount, lay, T, chunk=1 << 15):
    """C1 = Zt^T rho Zt over the 27-site 13-set-bit sector, accumulated in float64 from the float32 store."""
    require = ctx.require
    free21 = np.arange(1 << 21, dtype=np.int64)
    pc21 = np.bitwise_count(free21)
    R = sum(rcount[13 - bin(s).count("1")] for s in range(8))
    col = []
    p = 0
    for s in range(8):
        col.append(p); p += rcount[13 - bin(s).count("1")]
    C1 = np.zeros((R, R))
    states = 0
    for sa in range(8):
        Na = 13 - bin(sa).count("1")
        for sb in range(8):
            Nb = 13 - bin(sb).count("1")
            k = 13 - bin(sa).count("1") - bin(sb).count("1")
            fm = free21[pc21 == k]
            x = place(fm, T["free"]) | place(np.full(len(fm), sa), T["spec"]) | place(np.full(len(fm), sb), T["rspec"])
            ia = index_of(ctx, lay, Na, extract(x, T["ext"]), extract(x, T["A"]))
            ib = index_of(ctx, lay, Nb, extract(x, T["ext_rho"]), extract(x, T["A_rho"]))
            del x, fm
            Za, Zb = store[Na], store[Nb]
            acc = np.zeros((rcount[Na], rcount[Nb]))
            for c in range(0, len(ia), chunk):
                acc += Za(ia[c:c + chunk]).T @ Zb(ib[c:c + chunk])
            C1[col[sa]:col[sa] + rcount[Na], col[sb]:col[sb] + rcount[Nb]] = acc
            states += len(ia)
    require(states == math.comb(27, 13), "27-site sector coverage")
    return C1, col


def index_of(ctx, lay, N, u, m):
    off = lay[N]
    idx = off[u] + ctx.rank19[m].astype(np.int64)
    ctx.require(np.all(np.bitwise_count(m) == N - np.bitwise_count(u)), "pair sector of a 27-site mask")
    return idx


def ceiling_sqrt(q, grid):
    n = math.isqrt((q.numerator << (2 * grid)) // q.denominator)
    return Fraction(n + int(n * n * q.denominator < (q.numerator << (2 * grid))), 1 << grid)


def certify(ctx, b, tau, pad, claim, margin):
    """All three-hexagon steps after the local certificate. Returns a summary; raises on any failed check."""
    require, fut, log = ctx.require, ctx.fut, ctx.log
    tau_grid = math.ceil(tau * (1 << 40))
    TAU = Fraction(tau_grid, 1 << 40)
    tau_int = tau_grid << (UNIT - 40)
    blocks = {N: (deflate12(ctx, tau_int, TAU, pad) if N == 12 else deflate(ctx, N, tau_int, TAU, pad)) for N in SECTORS}
    # kept-mode coefficient Grams F^-1 = tau I + Gp^T Gp (exact integers, units 2^-56), block diagonal per sector
    Finv = {}
    for N in SECTORS:
        r = sum(bl["kept"] for bl in blocks[N])
        F = np.zeros((r, r), dtype=object)
        p = 0
        for bl in blocks[N]:
            q = bl["kept"]
            F[p:p + q, p:p + q] = bl["Finv"].astype(object)
            p += q
        Finv[N] = F
    Finv[11] = Finv[13]
    rcount = {N: Finv[N].shape[0] for N in (10, 11, 12, 13)}
    sig = {N: np.concatenate([bl["sig"] for bl in blocks[N]]) for N in SECTORS}
    w2 = {N: np.concatenate([np.full(bl["kept"], bl["w2"], dtype=np.float64) for bl in blocks[N]]) for N in SECTORS}
    w2[11] = w2[13]
    eps = {N: np.array([float(Finv[N][i, i] - tau_int) for i in range(rcount[N])]) * 2.0 ** -UNIT for N in SECTORS}
    # kept modes as float32 rows (exact integers before storage)
    store, norms, Dn = {}, {}, {}
    for N in (12, 13, 10):
        t0 = time.monotonic()
        Zh, S, cmap, gsel = modes(ctx, N, blocks[N])
        D = np.zeros((Zh.shape[1], Zh.shape[1]))
        for c in range(0, len(cmap), 1 << 15):
            A = rows(Zh, S, cmap, gsel, np.arange(c, min(c + (1 << 15), len(cmap))))
            D += A.T @ A
        del A
        norms[N] = np.sqrt(np.diag(D)) * (1 + 1e-9)
        Dn[N] = D
        # sanity: |Zt_i|^2 = 2 sigma_i eps_i for an exact eigenvector (proposal quality, not part of the proof)
        dev = float(np.max(np.abs(np.diag(D) / (w2[N] * sig[N] * eps[N]) - 1))) if len(sig[N]) else 0.0
        store[N] = (Zh, S, cmap, gsel)
        log(f"sector {N}: {Zh.shape[1]} mode vectors over {len(cmap):,} states ({len(Zh):,} stored) in {time.monotonic()-t0:.1f}s; "
            f"norm check max deviation {dev:.2e}; peak {fut.peak_mib():.0f} MiB")
    # sector 11 = bit complement of sector 13
    lay = {N: ctx.layout(N)[2] for N in (10, 11, 12, 13)}
    comp = comp_map(ctx)
    ctx.frames.clear(); ctx.masks.clear()
    store[11] = (store[13][0], store[13][1], store[13][2][comp], store[13][3][comp])
    del comp, Zh, S, cmap, gsel
    norms[11], Dn[11] = norms[13], Dn[13]
    T = rho_tables(ctx)
    t0 = time.monotonic()
    C1, col = tri_gram(ctx, {N: (lambda i, st=store[N]: rows(*st, i)) for N in (10, 11, 12, 13)}, rcount, lay, T)
    log(f"rotated cross Gram {C1.shape} in {time.monotonic()-t0:.1f}s, peak {fut.peak_mib():.0f} MiB")
    del store
    R = C1.shape[0]
    Nof = [13 - bin(s).count("1") for s in range(8)]
    nv = np.zeros(R); wv = np.zeros(R)
    for s in range(8):
        sl = slice(col[s], col[s] + rcount[Nof[s]])
        nv[sl] = norms[Nof[s]]; wv[sl] = 1 / np.sqrt(w2[Nof[s]])
    n3 = 3 * R
    diag_blocks = [(i * R + col[s], Nof[s]) for i in range(3) for s in range(8)]
    # M = W Mt W with Mt = [[Dt, C1, C1^T], [C1^T, Dt, C1], [C1, C1^T, Dt]], W = diag(1/sqrt(w2)), then symmetrized
    M = np.zeros((n3, n3))
    for p0, N in diag_blocks:
        M[p0:p0 + rcount[N], p0:p0 + rcount[N]] = Dn[N]
    for i in range(3):
        j, k = (i + 1) % 3, (i + 2) % 3
        M[i * R:(i + 1) * R, j * R:(j + 1) * R] = C1
        M[i * R:(i + 1) * R, k * R:(k + 1) * R] = C1.T
    wv3 = np.tile(wv, 3)
    M *= wv3[:, None]; M *= wv3[None, :]
    M += M.T; M *= 0.5
    nv3 = np.tile(nv, 3)
    # numerical cap: largest generalized eigenvalue of M against the block-diagonal F^-1 (proposal only)
    B = M.copy()
    for p0, N in diag_blocks:
        Li = np.linalg.inv(np.linalg.cholesky(Finv[N].astype(np.float64) * 2.0 ** -UNIT))
        sl = slice(p0, p0 + rcount[N])
        B[sl, :] = Li @ B[sl, :]
        B[:, sl] = B[:, sl] @ Li.T
    lam = float(np.linalg.eigvalsh(B)[-1])
    del B
    c = Fraction(math.ceil((lam + margin) * (1 << 40)), 1 << 40)
    # rigorous entrywise error of M (float32 storage and float64 accumulation), as Gershgorin row sums:
    # |E_ij| <= coef a_i a_j on the structural support (all cross-copy entries, same-spectator entries within a copy)
    kappa = 2.0 ** -24 * 1.0001
    gam = (1 << 22) * 2.0 ** -53 / (1 - (1 << 22) * 2.0 ** -53)
    coef = (gam + 2 * kappa + kappa * kappa + 8 * 2.0 ** -53) * 1.0001
    av = nv3 * wv3
    supp = np.empty(n3)
    total = float(av.sum())
    for i in range(3):
        cs = float(av[i * R:(i + 1) * R].sum())
        for s in range(8):
            sl = slice(i * R + col[s], i * R + col[s] + rcount[Nof[s]])
            supp[sl] = (total - cs) + float(av[sl].sum())
    rowE = float(np.max(coef * av * supp)) * (1 + 1e-9)
    # integer matrix: floor(c F^-1) - rint(M) - reserve, in units 2^-56
    cnum, cden = c.numerator, c.denominator
    capF = {}
    for N in (10, 11, 12, 13):
        v = (Finv[N] * cnum) // cden
        require(all(abs(int(x)) < (1 << 62) for x in v.flat), "cap entry range")
        capF[N] = v.astype(np.int64)
    Tm = np.zeros((n3, n3), dtype=np.int64)
    for p0, N in diag_blocks:
        Tm[p0:p0 + rcount[N], p0:p0 + rcount[N]] = capF[N]
    for i0 in range(0, n3, 512):
        Mi = np.rint(M[i0:i0 + 512] * 2.0 ** UNIT)
        require(np.all(np.abs(Mi) < 2.0 ** 62), "Gram entry range")
        Tm[i0:i0 + 512] -= Mi.astype(np.int64)
    del M, Mi
    reserve = math.ceil(rowE * 2.0 ** UNIT) + math.ceil(1.5 * n3) + 1
    Tm[np.diag_indices_from(Tm)] -= reserve
    require(np.array_equal(Tm, Tm.T), "triangle congruence symmetry")
    slack, prec = fut.positive(Tm)
    log(f"triangle certificate: order {n3}, numerical lambda {lam:.10f}, cap c = {c} = {float(c):.10f}, "
        f"error row sum {rowE:.3e}, exact slack {slack}")
    Lam = 3 * TAU + c
    NM = max(v for v in ctx.nm.values())
    err2 = Fraction(24 * NM, 1 << (2 * 28))
    mu = (ceiling_sqrt(Lam, 40) + ceiling_sqrt(err2, 40)) ** 2
    bound = b - mu / 6
    log(f"b = {b}, 3 tau + c = {float(Lam):.10f}, frame error squared {float(err2):.3e}, mu = {float(mu):.10f}, "
        f"lower bound {float(bound):.10f}")
    require(claim <= bound, "claimed endpoint exceeds verified bound")
    return {"tau": str(TAU), "c": str(c), "lambda_numeric": lam, "Lambda": str(Lam), "mu": str(mu),
            "bound": str(bound), "bound_float": float(bound), "claim": str(claim), "triangle_slack": int(slack),
            "kept": {N: rcount[N] for N in (10, 11, 12, 13)}, "order": n3,
            "sector_blocks": {N: [{k: v for k, v in bl.items() if k not in ("x", "Finv", "sig")} for bl in blocks[N]]
                              for N in SECTORS}}


def comp_map(ctx):
    """Sector-11 layout index -> sector-13 layout index of the bit-complemented 24-site mask."""
    sec11, _, off11 = ctx.layout(11)
    _, _, off13 = ctx.layout(13)
    full = (1 << ctx.NS) - 1
    out = np.empty(int(off11[-1]), dtype=np.int32)
    for u in range(32):
        ms = sec11[u][0]
        out[off11[u]:off11[u + 1]] = off13[31 - u] + ctx.rank19[full ^ ms.astype(np.int64)]
    return out


def main():
    global START
    START = time.monotonic()
    require(np.finfo(np.float64).nmant == 52 and np.dtype(np.int64).itemsize == 8, "unsupported arithmetic")
    data = json.loads(zlib.decompress(base64.b85decode(PAYLOAD)))
    pts, masks, Y, b = local(data, ROOTS)
    require(sorted(Y) == [5, 6, 7, 8, 9], "stored frame levels")
    log = lambda *a: print(f"[{time.monotonic()-START:7.1f}s]", *a, file=sys.stderr, flush=True)
    log(f"local certificate done, frame columns {[(k, Y[k].shape[1]) for k in sorted(Y)]}, peak {peak_mib():.0f} MiB")
    ctx = Ctx(sys.modules[__name__], pts, {k: masks[k] for k in Y}, Y, log)
    out = certify(ctx, b, Fraction("0.045"), 1e-6, Fraction(LOWER), 5e-6)
    log(f"verified the local certificate and the three-hexagon step in {time.monotonic()-START:.2f}s, "
        f"peak RSS {peak_mib():.1f} MiB; lower bound {out['bound_float']:.10f}")
    print(json.dumps({"interval":[LOWER,"-3/8"]}))


if __name__ == "__main__":
    main()
