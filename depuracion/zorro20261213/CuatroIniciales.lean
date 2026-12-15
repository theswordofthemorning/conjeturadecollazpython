/- Entrada al quinto bloque. En el primero se usa la obstrucción
   de la rama impar para el derecho de tipo 1 al leer el primer par. -/
import CentroBloque
import DerechosBloque
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 3400000
attribute [local irreducible] iterar peso T QuinceMenos.pendientes

theorem parDeBloque {x E : Nat} (q : 3 ∣ x+1)
    (d : 2^(4*(E+1)) ∣ 11*(x+1)+27) :
    iterar (4*E) x%3=2 := by
  cases E with
  | zero =>
    rw [Nat.mul_zero,iterar]
    omega
  | succ E =>
    obtain ⟨b,t⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2
      (show 4*(E+1)≤4*(E+1+1) by omega)) d
    have v := (bloquesSalida t).2
    obtain ⟨z,r⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 3 (show 1≤3*(E+1) by omega))
      (Nat.dvd_mul_right _ b)
    rw [Nat.pow_one] at r
    omega

theorem unCorteBloque {n s q E i : Nat} (p : n%589824 ∈ QuinceMenos.pendientes)
    (lo : 11≤peso 16 n) (u : 1≤s) (f : iterar 16 n+1=2^s*q)
    (b : i<4) (l : E<84) (d : 2^(4*(E+1)) ∣ 11*(iterar (16+s) n+1)+27)
    (a : 0<4*E+i → Falla n (16+s+(4*E+i))) :
    Falla n (16+s+(4*E+i+1)) := by
  have t := marcaBloque b d
  have h := unos f
  rw [←Salidas.sumar] at h
  have v : 3 ∣ iterar (16+s) n+1 := by
    rw [h]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 3 u) (Nat.dvd_mul_right _ _)
  have g := escalaCentro (i:=i) (E:=E) u lo
  have e : peso (16+s+(4*E+i+1)) n=peso 16 n+s+(3*E+i) := by
    rw [sumaPesos,t.1,sumaPesos,pesoUnos (show 2^s ∣ iterar 16 n+1 from ⟨_,f⟩)]
  rw [←e] at g
  have r := derechosBloque (a:=2) lo u f b l (Or.inr rfl) (by omega) d
  by_cases z : i=0
  · subst i
    have m : SinDos n (16+s+(4*E+0)) := by
      by_cases c : E=0
      · subst E
        simpa using antesBloque p u f
      · have w := a (by omega)
        exact ⟨w.1,w.2.2⟩
    have g1 : iterar (16+s+(4*E+0)) n%2=0 := by rw [Salidas.sumar]; exact t.2.2.mpr rfl
    have g2 : iterar (16+s+(4*E+0)) n%3=2 := by rw [Salidas.sumar,Nat.add_zero]; exact parDeBloque v d
    rw [←Nat.add_assoc (16+s)] at g r ⊢
    have y := pasaPar g1 g g2 m
    exact ⟨y.1,y.2,r⟩
  · have j := derechosBloque (a:=1) lo u f b l (Or.inl rfl) (by omega) d
    have k : iterar (16+s+(4*E+i)) n%2=1 := by
      rw [Salidas.sumar]
      have := mt t.2.2.mp z
      omega
    rw [←Nat.add_assoc (16+s)] at g r j ⊢
    exact ⟨pasaImpar k g (a (by omega)),j,r⟩

theorem cortesIniciales {n s q E : Nat} (p : n%589824 ∈ QuinceMenos.pendientes)
    (lo : 11≤peso 16 n) (u : 1≤s) (f : iterar 16 n+1=2^s*q)
    (d : 2^(4*E) ∣ 11*(iterar (16+s) n+1)+27) (j : Nat)
    (l : j≤4*E) (g : j≤4*84) (a : 0<j) : Falla n (16+s+j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have v := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 4*(j/4+1)≤4*E by omega)) d
    have z := unCorteBloque p lo u f (show j%4<4 by omega) (by omega : j/4<84) v
    rw [show 4*(j/4)+j%4=j by omega] at z
    exact z (ih (by omega) (by omega))

#print axioms unCorteBloque
#print axioms cortesIniciales
end RamaImpar
