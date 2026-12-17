import Banda

namespace Banda

theorem via1 {Y v : Nat} (_hY : 0<Y) (h : Hipotesis Y)
    (hl : 9*Y≤(18*v+1)) (hu : (18*v+1)≤48*Y) :
    Une (18*v+1) (18*v+2) := by
  have h0 : Une (18*v+1) (36*v+2) := dos h (by omega)
  have h1 : Une (36*v+2) (144*v+7) := menos (by omega)
  have h2 : Une (192*v+9) (144*v+7) := mas (48*v+2) (by omega)
  have h3 : Une (64*v+3) (192*v+9) := tres h (by omega)
  have h4 : Une (16*v+1) (64*v+3) := menos (by omega)
  have h5 : Une (16*v+1) (12*v+1) := mas (4*v+0) (by omega)
  have h6 : Une (12*v+1) (9*v+1) := mas (3*v+0) (by omega)
  have h7 : Une (9*v+1) (18*v+2) := dos h (by omega)
  exact h0.encadena (h1.encadena (h2.inv.encadena (h3.inv.encadena (h4.inv.encadena (h5.encadena (h6.encadena (h7)))))))

theorem via2 {Y v : Nat} (_hY : 0<Y) (h : Hipotesis Y)
    (hl : 9*Y≤(18*v+2)) (hu : (18*v+2)≤48*Y) :
    Une (18*v+2) (18*v+3) := by
  have h0 : Une (18*v+2) (72*v+7) := menos (by omega)
  have h1 : Une (96*v+9) (72*v+7) := mas (24*v+2) (by omega)
  have h2 : Une (32*v+3) (96*v+9) := tres h (by omega)
  have h3 : Une (8*v+1) (32*v+3) := menos (by omega)
  have h4 : Une (8*v+1) (6*v+1) := mas (2*v+0) (by omega)
  have h5 : Une (6*v+1) (18*v+3) := tres h (by omega)
  exact h0.encadena (h1.inv.encadena (h2.inv.encadena (h3.inv.encadena (h4.encadena (h5)))))

theorem via4 {Y v : Nat} (_hY : 0<Y) (h : Hipotesis Y)
    (hl : 9*Y≤(18*v+4)) (hu : (18*v+4)≤48*Y) :
    Une (18*v+4) (18*v+5) := by
  have h0 : Une (9*v+2) (18*v+4) := dos h (by omega)
  have h1 : Une (9*v+2) (36*v+7) := menos (by omega)
  have h2 : Une (48*v+9) (36*v+7) := mas (12*v+2) (by omega)
  have h3 : Une (16*v+3) (48*v+9) := tres h (by omega)
  have h4 : Une (4*v+1) (16*v+3) := menos (by omega)
  have h5 : Une (4*v+1) (3*v+1) := mas (1*v+0) (by omega)
  have h6 : Une (3*v+1) (6*v+2) := dos h (by omega)
  have h7 : Une (6*v+2) (24*v+7) := menos (by omega)
  have h8 : Une (32*v+9) (24*v+7) := mas (8*v+2) (by omega)
  have h9 : Une (32*v+9) (128*v+35) := menos (by omega)
  have h10 : Une (128*v+35) (384*v+105) := tres h (by omega)
  have h11 : Une (384*v+105) (288*v+79) := mas (96*v+26) (by omega)
  have h12 : Une (72*v+20) (288*v+79) := menos (by omega)
  have h13 : Une (36*v+10) (72*v+20) := dos h (by omega)
  have h14 : Une (18*v+5) (36*v+10) := dos h (by omega)
  exact h0.inv.encadena (h1.encadena (h2.inv.encadena (h3.inv.encadena (h4.inv.encadena (h5.encadena (h6.encadena (h7.encadena (h8.inv.encadena (h9.encadena (h10.encadena (h11.encadena (h12.inv.encadena (h13.inv.encadena (h14.inv))))))))))))))

theorem via5 {Y v : Nat} (_hY : 0<Y) (h : Hipotesis Y)
    (hl : 9*Y≤(18*v+5)) (hu : (18*v+5)≤48*Y) :
    Une (18*v+5) (18*v+6) := by
  have h0 : Une (18*v+5) (36*v+10) := dos h (by omega)
  have h1 : Une (36*v+10) (72*v+20) := dos h (by omega)
  have h2 : Une (72*v+20) (288*v+79) := menos (by omega)
  have h3 : Une (384*v+105) (288*v+79) := mas (96*v+26) (by omega)
  have h4 : Une (128*v+35) (384*v+105) := tres h (by omega)
  have h5 : Une (32*v+9) (128*v+35) := menos (by omega)
  have h6 : Une (32*v+9) (24*v+7) := mas (8*v+2) (by omega)
  have h7 : Une (6*v+2) (24*v+7) := menos (by omega)
  have h8 : Une (6*v+2) (18*v+6) := tres h (by omega)
  exact h0.encadena (h1.encadena (h2.encadena (h3.inv.encadena (h4.inv.encadena (h5.inv.encadena (h6.encadena (h7.inv.encadena (h8))))))))

theorem via7 {Y v : Nat} (_hY : 0<Y) (h : Hipotesis Y)
    (hl : 9*Y≤(18*v+7)) (hu : (18*v+7)≤48*Y) :
    Une (18*v+7) (18*v+8) := by
  have h0 : Une (24*v+9) (18*v+7) := mas (6*v+2) (by omega)
  have h1 : Une (8*v+3) (24*v+9) := tres h (by omega)
  have h2 : Une (2*v+1) (8*v+3) := menos (by omega)
  have h3 : Une (2*v+1) (4*v+2) := dos h (by omega)
  have h4 : Une (4*v+2) (16*v+7) := menos (by omega)
  have h5 : Une (16*v+7) (48*v+21) := tres h (by omega)
  have h6 : Une (48*v+21) (36*v+16) := mas (12*v+5) (by omega)
  have h7 : Une (18*v+8) (36*v+16) := dos h (by omega)
  exact h0.inv.encadena (h1.inv.encadena (h2.inv.encadena (h3.encadena (h4.encadena (h5.encadena (h6.encadena (h7.inv)))))))

theorem via8 {Y v : Nat} (_hY : 0<Y) (h : Hipotesis Y)
    (hl : 9*Y≤(18*v+8)) (hu : (18*v+8)≤48*Y) :
    Une (18*v+8) (18*v+9) := by
  have h0 : Une (18*v+8) (36*v+16) := dos h (by omega)
  have h1 : Une (48*v+21) (36*v+16) := mas (12*v+5) (by omega)
  have h2 : Une (16*v+7) (48*v+21) := tres h (by omega)
  have h3 : Une (4*v+2) (16*v+7) := menos (by omega)
  have h4 : Une (4*v+2) (12*v+6) := tres h (by omega)
  have h5 : Une (12*v+6) (18*v+9) := cambio (6*v+3) (by omega)
  exact h0.encadena (h1.inv.encadena (h2.inv.encadena (h3.inv.encadena (h4.encadena (h5)))))

theorem via10 {Y v : Nat} (_hY : 0<Y) (h : Hipotesis Y)
    (hl : 9*Y≤(18*v+10)) (hu : (18*v+10)≤48*Y) :
    Une (18*v+10) (18*v+11) := by
  have h0 : Une (18*v+10) (36*v+20) := dos h (by omega)
  have h1 : Une (36*v+20) (144*v+79) := menos (by omega)
  have h2 : Une (192*v+105) (144*v+79) := mas (48*v+26) (by omega)
  have h3 : Une (64*v+35) (192*v+105) := tres h (by omega)
  have h4 : Une (16*v+9) (64*v+35) := menos (by omega)
  have h5 : Une (16*v+9) (12*v+7) := mas (4*v+2) (by omega)
  have h6 : Une (3*v+2) (12*v+7) := menos (by omega)
  have h7 : Une (3*v+2) (6*v+4) := dos h (by omega)
  have h8 : Une (8*v+5) (6*v+4) := mas (2*v+1) (by omega)
  have h9 : Une (8*v+5) (32*v+19) := menos (by omega)
  have h10 : Une (32*v+19) (96*v+57) := tres h (by omega)
  have h11 : Une (96*v+57) (72*v+43) := mas (24*v+14) (by omega)
  have h12 : Une (18*v+11) (72*v+43) := menos (by omega)
  exact h0.encadena (h1.encadena (h2.inv.encadena (h3.inv.encadena (h4.inv.encadena (h5.encadena (h6.inv.encadena (h7.encadena (h8.inv.encadena (h9.encadena (h10.encadena (h11.encadena (h12.inv))))))))))))

theorem via11 {Y v : Nat} (_hY : 0<Y) (h : Hipotesis Y)
    (hl : 9*Y≤(18*v+11)) (hu : (18*v+11)≤48*Y) :
    Une (18*v+11) (18*v+12) := by
  have h0 : Une (18*v+11) (72*v+43) := menos (by omega)
  have h1 : Une (96*v+57) (72*v+43) := mas (24*v+14) (by omega)
  have h2 : Une (32*v+19) (96*v+57) := tres h (by omega)
  have h3 : Une (8*v+5) (32*v+19) := menos (by omega)
  have h4 : Une (8*v+5) (6*v+4) := mas (2*v+1) (by omega)
  have h5 : Une (6*v+4) (18*v+12) := tres h (by omega)
  exact h0.encadena (h1.inv.encadena (h2.inv.encadena (h3.inv.encadena (h4.encadena (h5)))))

theorem via13 {Y v : Nat} (_hY : 0<Y) (h : Hipotesis Y)
    (hl : 9*Y≤(18*v+13)) (hu : (18*v+13)≤48*Y) :
    Une (18*v+13) (18*v+14) := by
  have h0 : Une (18*v+13) (36*v+26) := dos h (by omega)
  have h1 : Une (36*v+26) (72*v+52) := dos h (by omega)
  have h2 : Une (96*v+69) (72*v+52) := mas (24*v+17) (by omega)
  have h3 : Une (32*v+23) (96*v+69) := tres h (by omega)
  have h4 : Une (8*v+6) (32*v+23) := menos (by omega)
  have h5 : Une (8*v+6) (12*v+9) := cambio (4*v+3) (by omega)
  have h6 : Une (12*v+9) (9*v+7) := mas (3*v+2) (by omega)
  have h7 : Une (9*v+7) (18*v+14) := dos h (by omega)
  exact h0.encadena (h1.encadena (h2.inv.encadena (h3.inv.encadena (h4.inv.encadena (h5.encadena (h6.encadena (h7)))))))

theorem via14 {Y v : Nat} (_hY : 0<Y) (h : Hipotesis Y)
    (hl : 9*Y≤(18*v+14)) (hu : (18*v+14)≤48*Y) :
    Une (18*v+14) (18*v+15) := by
  have h0 : Une (18*v+14) (36*v+28) := dos h (by omega)
  have h1 : Une (36*v+28) (72*v+56) := dos h (by omega)
  have h2 : Une (72*v+56) (288*v+223) := menos (by omega)
  have h3 : Une (384*v+297) (288*v+223) := mas (96*v+74) (by omega)
  have h4 : Une (128*v+99) (384*v+297) := tres h (by omega)
  have h5 : Une (32*v+25) (128*v+99) := menos (by omega)
  have h6 : Une (32*v+25) (24*v+19) := mas (8*v+6) (by omega)
  have h7 : Une (6*v+5) (24*v+19) := menos (by omega)
  have h8 : Une (6*v+5) (18*v+15) := tres h (by omega)
  exact h0.encadena (h1.encadena (h2.encadena (h3.inv.encadena (h4.inv.encadena (h5.inv.encadena (h6.encadena (h7.inv.encadena (h8))))))))

theorem via16 {Y v : Nat} (_hY : 0<Y) (h : Hipotesis Y)
    (hl : 9*Y≤(18*v+16)) (hu : (18*v+16)≤48*Y) :
    Une (18*v+16) (18*v+17) := by
  have h0 : Une (24*v+21) (18*v+16) := mas (6*v+5) (by omega)
  have h1 : Une (8*v+7) (24*v+21) := tres h (by omega)
  have h2 : Une (2*v+2) (8*v+7) := menos (by omega)
  have h3 : Une (2*v+2) (4*v+4) := dos h (by omega)
  have h4 : Une (4*v+4) (16*v+15) := menos (by omega)
  have h5 : Une (16*v+15) (48*v+45) := tres h (by omega)
  have h6 : Une (48*v+45) (36*v+34) := mas (12*v+11) (by omega)
  have h7 : Une (18*v+17) (36*v+34) := dos h (by omega)
  exact h0.inv.encadena (h1.inv.encadena (h2.inv.encadena (h3.encadena (h4.encadena (h5.encadena (h6.encadena (h7.inv)))))))

theorem via17 {Y v : Nat} (_hY : 0<Y) (h : Hipotesis Y)
    (hl : 9*Y≤(18*v+17)) (hu : (18*v+17)≤48*Y) :
    Une (18*v+17) (18*v+18) := by
  have h0 : Une (18*v+17) (36*v+34) := dos h (by omega)
  have h1 : Une (48*v+45) (36*v+34) := mas (12*v+11) (by omega)
  have h2 : Une (16*v+15) (48*v+45) := tres h (by omega)
  have h3 : Une (4*v+4) (16*v+15) := menos (by omega)
  have h4 : Une (4*v+4) (12*v+12) := tres h (by omega)
  have h5 : Une (12*v+12) (18*v+18) := cambio (6*v+6) (by omega)
  exact h0.encadena (h1.inv.encadena (h2.inv.encadena (h3.inv.encadena (h4.encadena (h5)))))

theorem unidad {Y n : Nat} (hY : 0<Y) (h : Hipotesis Y)
    (hl : 9*Y≤n) (hu : n≤48*Y) (hn : n%3≠0) : Une n (n+1) := by
  by_cases e1 : n%18=1
  · have a := via1 (v:=n/18) hY h (by omega) (by omega)
    rwa [show 18*(n/18)+1=n by omega, show 18*(n/18)+2=n+1 by omega] at a
  by_cases e2 : n%18=2
  · have a := via2 (v:=n/18) hY h (by omega) (by omega)
    rwa [show 18*(n/18)+2=n by omega, show 18*(n/18)+3=n+1 by omega] at a
  by_cases e4 : n%18=4
  · have a := via4 (v:=n/18) hY h (by omega) (by omega)
    rwa [show 18*(n/18)+4=n by omega, show 18*(n/18)+5=n+1 by omega] at a
  by_cases e5 : n%18=5
  · have a := via5 (v:=n/18) hY h (by omega) (by omega)
    rwa [show 18*(n/18)+5=n by omega, show 18*(n/18)+6=n+1 by omega] at a
  by_cases e7 : n%18=7
  · have a := via7 (v:=n/18) hY h (by omega) (by omega)
    rwa [show 18*(n/18)+7=n by omega, show 18*(n/18)+8=n+1 by omega] at a
  by_cases e8 : n%18=8
  · have a := via8 (v:=n/18) hY h (by omega) (by omega)
    rwa [show 18*(n/18)+8=n by omega, show 18*(n/18)+9=n+1 by omega] at a
  by_cases e10 : n%18=10
  · have a := via10 (v:=n/18) hY h (by omega) (by omega)
    rwa [show 18*(n/18)+10=n by omega, show 18*(n/18)+11=n+1 by omega] at a
  by_cases e11 : n%18=11
  · have a := via11 (v:=n/18) hY h (by omega) (by omega)
    rwa [show 18*(n/18)+11=n by omega, show 18*(n/18)+12=n+1 by omega] at a
  by_cases e13 : n%18=13
  · have a := via13 (v:=n/18) hY h (by omega) (by omega)
    rwa [show 18*(n/18)+13=n by omega, show 18*(n/18)+14=n+1 by omega] at a
  by_cases e14 : n%18=14
  · have a := via14 (v:=n/18) hY h (by omega) (by omega)
    rwa [show 18*(n/18)+14=n by omega, show 18*(n/18)+15=n+1 by omega] at a
  by_cases e16 : n%18=16
  · have a := via16 (v:=n/18) hY h (by omega) (by omega)
    rwa [show 18*(n/18)+16=n by omega, show 18*(n/18)+17=n+1 by omega] at a
  by_cases e17 : n%18=17
  · have a := via17 (v:=n/18) hY h (by omega) (by omega)
    rwa [show 18*(n/18)+17=n by omega, show 18*(n/18)+18=n+1 by omega] at a
  omega

#print axioms unidad
end Banda
