import Banda

namespace Banda

theorem impar3 {Y v : Nat} (_hY : 0<Y) (h : Impares Y)
    (hl : 512*Y≤(24*v+3)) (hu : (24*v+3)≤768*Y) :
    Une (24*v+3) (24*v+4) := by
  have h0 : Une (6*v+1) (24*v+3) := menos (by omega)
  have h1 : Une (6*v+1) (18*v+3) := tresImpar h (by omega)
  have h2 : Une (18*v+3) (36*v+6) := dosImpar h (by omega)
  have h3 : Une (24*v+4) (36*v+6) := cambio (12*v+2) (by omega)
  exact h0.inv.encadena (h1.encadena (h2.encadena (h3.inv)))

theorem impar7 {Y v : Nat} (_hY : 0<Y) (h : Impares Y)
    (hl : 512*Y≤(24*v+7)) (hu : (24*v+7)≤768*Y) :
    Une (24*v+7) (24*v+8) := by
  have h0 : Une (6*v+2) (24*v+7) := menos (by omega)
  have h1 : Une (6*v+2) (9*v+3) := cambio (3*v+1) (by omega)
  have h2 : Une (9*v+3) (36*v+11) := menos (by omega)
  have h3 : Une (36*v+11) (144*v+43) := menos (by omega)
  have h4 : Une (192*v+57) (144*v+43) := mas (48*v+14) (by omega)
  have h5 : Une (64*v+19) (192*v+57) := tresImpar h (by omega)
  have h6 : Une (16*v+5) (64*v+19) := menos (by omega)
  have h7 : Une (16*v+5) (12*v+4) := mas (4*v+1) (by omega)
  have h8 : Une (12*v+4) (18*v+6) := cambio (6*v+2) (by omega)
  have h9 : Une (18*v+6) (27*v+9) := cambio (9*v+3) (by omega)
  have h10 : Une (27*v+9) (108*v+35) := menos (by omega)
  have h11 : Une (108*v+35) (216*v+70) := dosImpar h (by omega)
  have h12 : Une (288*v+93) (216*v+70) := mas (72*v+23) (by omega)
  have h13 : Une (96*v+31) (288*v+93) := tresImpar h (by omega)
  have h14 : Une (24*v+8) (96*v+31) := menos (by omega)
  exact h0.inv.encadena (h1.encadena (h2.encadena (h3.encadena (h4.inv.encadena (h5.inv.encadena (h6.inv.encadena (h7.encadena (h8.encadena (h9.encadena (h10.encadena (h11.encadena (h12.inv.encadena (h13.inv.encadena (h14.inv))))))))))))))

theorem impar11 {Y v : Nat} (_hY : 0<Y) (h : Impares Y)
    (hl : 512*Y≤(24*v+11)) (hu : (24*v+11)≤768*Y) :
    Une (24*v+11) (24*v+12) := by
  have h0 : Une (6*v+3) (24*v+11) := menos (by omega)
  have h1 : Une (6*v+3) (18*v+9) := tresImpar h (by omega)
  have h2 : Une (18*v+9) (36*v+18) := dosImpar h (by omega)
  have h3 : Une (24*v+12) (36*v+18) := cambio (12*v+6) (by omega)
  exact h0.inv.encadena (h1.encadena (h2.encadena (h3.inv)))

theorem impar15 {Y v : Nat} (_hY : 0<Y) (h : Impares Y)
    (hl : 512*Y≤(24*v+15)) (hu : (24*v+15)≤768*Y) :
    Une (24*v+15) (24*v+16) := by
  have h0 : Une (6*v+4) (24*v+15) := menos (by omega)
  have h1 : Une (6*v+4) (9*v+6) := cambio (3*v+2) (by omega)
  have h2 : Une (9*v+6) (36*v+23) := menos (by omega)
  have h3 : Une (36*v+23) (108*v+69) := tresImpar h (by omega)
  have h4 : Une (108*v+69) (216*v+138) := dosImpar h (by omega)
  have h5 : Une (144*v+92) (216*v+138) := cambio (72*v+46) (by omega)
  have h6 : Une (144*v+92) (576*v+367) := menos (by omega)
  have h7 : Une (768*v+489) (576*v+367) := mas (192*v+122) (by omega)
  have h8 : Une (256*v+163) (768*v+489) := tresImpar h (by omega)
  have h9 : Une (64*v+41) (256*v+163) := menos (by omega)
  have h10 : Une (64*v+41) (48*v+31) := mas (16*v+10) (by omega)
  have h11 : Une (12*v+8) (48*v+31) := menos (by omega)
  have h12 : Une (12*v+8) (18*v+12) := cambio (6*v+4) (by omega)
  have h13 : Une (18*v+12) (27*v+18) := cambio (9*v+6) (by omega)
  have h14 : Une (27*v+18) (108*v+71) := menos (by omega)
  have h15 : Une (108*v+71) (216*v+142) := dosImpar h (by omega)
  have h16 : Une (288*v+189) (216*v+142) := mas (72*v+47) (by omega)
  have h17 : Une (96*v+63) (288*v+189) := tresImpar h (by omega)
  have h18 : Une (24*v+16) (96*v+63) := menos (by omega)
  exact h0.inv.encadena (h1.encadena (h2.encadena (h3.encadena (h4.encadena (h5.inv.encadena (h6.encadena (h7.inv.encadena (h8.inv.encadena (h9.inv.encadena (h10.encadena (h11.inv.encadena (h12.encadena (h13.encadena (h14.encadena (h15.encadena (h16.inv.encadena (h17.inv.encadena (h18.inv))))))))))))))))))

theorem impar19 {Y v : Nat} (_hY : 0<Y) (h : Impares Y)
    (hl : 512*Y≤(24*v+19)) (hu : (24*v+19)≤768*Y) :
    Une (24*v+19) (24*v+20) := by
  have h0 : Une (6*v+5) (24*v+19) := menos (by omega)
  have h1 : Une (6*v+5) (18*v+15) := tresImpar h (by omega)
  have h2 : Une (18*v+15) (36*v+30) := dosImpar h (by omega)
  have h3 : Une (24*v+20) (36*v+30) := cambio (12*v+10) (by omega)
  exact h0.inv.encadena (h1.encadena (h2.encadena (h3.inv)))

theorem impar23 {Y v : Nat} (_hY : 0<Y) (h : Impares Y)
    (hl : 512*Y≤(24*v+23)) (hu : (24*v+23)≤768*Y) :
    Une (24*v+23) (24*v+24) := by
  have h0 : Une (6*v+6) (24*v+23) := menos (by omega)
  have h1 : Une (6*v+6) (9*v+9) := cambio (3*v+3) (by omega)
  have h2 : Une (9*v+9) (36*v+35) := menos (by omega)
  have h3 : Une (36*v+35) (72*v+70) := dosImpar h (by omega)
  have h4 : Une (96*v+93) (72*v+70) := mas (24*v+23) (by omega)
  have h5 : Une (32*v+31) (96*v+93) := tresImpar h (by omega)
  have h6 : Une (8*v+8) (32*v+31) := menos (by omega)
  have h7 : Une (8*v+8) (12*v+12) := cambio (4*v+4) (by omega)
  have h8 : Une (12*v+12) (18*v+18) := cambio (6*v+6) (by omega)
  have h9 : Une (18*v+18) (27*v+27) := cambio (9*v+9) (by omega)
  have h10 : Une (27*v+27) (108*v+107) := menos (by omega)
  have h11 : Une (108*v+107) (216*v+214) := dosImpar h (by omega)
  have h12 : Une (288*v+285) (216*v+214) := mas (72*v+71) (by omega)
  have h13 : Une (96*v+95) (288*v+285) := tresImpar h (by omega)
  have h14 : Une (24*v+24) (96*v+95) := menos (by omega)
  exact h0.inv.encadena (h1.encadena (h2.encadena (h3.encadena (h4.inv.encadena (h5.inv.encadena (h6.inv.encadena (h7.encadena (h8.encadena (h9.encadena (h10.encadena (h11.encadena (h12.inv.encadena (h13.inv.encadena (h14.inv))))))))))))))

theorem tres_cuatro {Y n : Nat} (hY : 0<Y) (h : Impares Y)
    (hl : 512*Y≤n) (hu : n≤768*Y) (hn : n%4=3) : Une n (n+1) := by
  by_cases e3 : n%24=3
  · have a := impar3 (v:=n/24) hY h (by omega) (by omega)
    rwa [show 24*(n/24)+3=n by omega, show 24*(n/24)+4=n+1 by omega] at a
  by_cases e7 : n%24=7
  · have a := impar7 (v:=n/24) hY h (by omega) (by omega)
    rwa [show 24*(n/24)+7=n by omega, show 24*(n/24)+8=n+1 by omega] at a
  by_cases e11 : n%24=11
  · have a := impar11 (v:=n/24) hY h (by omega) (by omega)
    rwa [show 24*(n/24)+11=n by omega, show 24*(n/24)+12=n+1 by omega] at a
  by_cases e15 : n%24=15
  · have a := impar15 (v:=n/24) hY h (by omega) (by omega)
    rwa [show 24*(n/24)+15=n by omega, show 24*(n/24)+16=n+1 by omega] at a
  by_cases e19 : n%24=19
  · have a := impar19 (v:=n/24) hY h (by omega) (by omega)
    rwa [show 24*(n/24)+19=n by omega, show 24*(n/24)+20=n+1 by omega] at a
  by_cases e23 : n%24=23
  · have a := impar23 (v:=n/24) hY h (by omega) (by omega)
    rwa [show 24*(n/24)+23=n by omega, show 24*(n/24)+24=n+1 by omega] at a
  omega

#print axioms tres_cuatro
end Banda
