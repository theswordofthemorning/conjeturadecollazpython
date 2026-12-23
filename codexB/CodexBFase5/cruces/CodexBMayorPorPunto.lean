import CodexBDieciochoMaximos

/- Codex B · Del extremo de cada una de las 18 progresiones a
   todos sus índices. El peso controla el cociente y, en caso
   de empate, decide el representante acotado. -/
namespace CodexBMayorPorPunto
open Salidas (iterar)
open Reinicios (peso)
open CodexBArranque (P)
open CodexBTarjetas45 (Ficha finales fichas datos fin viaja afin)
open CodexBEncuentroDieciseis (viajero)
open CodexBResiduoTrazo (modulo avanza tamano)
open CodexBDieciochoMaximos (estan todas)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes fichas finales
variable {a : Ficha} {v w r n k s h : ℕ}

def B := modulo 44 2

theorem ficha (f : a∈finales) : a∈fichas := by
  rw [fichas];exact List.mem_append.mpr (Or.inl f)

theorem forma (f : a∈finales) (n : ℕ) :
    a.w n=a.w 0+B*n ∧ iterar 44 (a.w n)=a.g+3^a.h*n := by
  refine ⟨?_,?_⟩
  · unfold Ficha.w P B modulo
    rw [fin f]
    ring
  have e := afin (ficha f) n
  rwa [fin f] at e

theorem al_origen (f : a∈finales) (p : viajero w) (e : iterar 44 w=a.g) :
    w≤a.w 0 ∧ a.h≤2+peso 44 w := CodexBMaximoEnBase.base estan todas f p e

theorem mismo (v k : ℕ) : viajero (v+B*k) ↔ viajero v := by
  rw [viajero,viajero,show B=589824*2^28 by rfl,mul_assoc,Nat.add_mul_mod_self_left]

theorem amortigua (t : h<s) (g : v<3^h) (l : 0<n)
    (e : r+3^s*k=v+3^h*n) : k<n := by
  by_contra! u
  have m : 3^(h+1)≤3^s := Nat.pow_le_pow_right (by decide) t
  rw [pow_succ'] at m
  have b := Nat.mul_le_mul m u
  rw [mul_assoc] at b
  have d : 3^h≤3^h*n := by simpa using Nat.mul_le_mul_left (3^h) l
  omega

theorem levanta (f : a∈finales) (p : viajero r) (u : r<B)
    (e : iterar 44 r+3^(2+peso 44 r)*k=a.g+3^a.h*n) :
    r+B*k≤a.w 0+B*n := by
  have l := (datos (ficha f)).2.2.2.2.2
  have v : iterar 44 r<3^(2+peso 44 r) := by
    rw [add_comm,pow_add]
    exact tamano (J:=44) (b:=3^2) u
  by_cases o : n=0
  · rw [o,mul_zero,add_zero] at e ⊢
    exact (al_origen f ((mismo r k).mpr p) ((avanza r 44 2 k).1.trans e)).1
  rcases le_or_gt (2+peso 44 r) a.h with t|t
  · let m := 3^(2+peso 44 r)
    have c : a.g%m=iterar 44 r := by
      have b := congrArg (fun x=>x%m) e
      have d : m∣3^a.h := pow_dvd_pow 3 t
      obtain ⟨j,rj⟩ := d
      change (iterar 44 r+m*k)%m=(a.g+3^a.h*n)%m at b
      rw [rj,mul_assoc,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt v] at b
      exact b.symm
    have d := avanza r 44 2 (a.g/m)
    have b : iterar 44 (r+B*(a.g/m))=a.g := by
      rw [B,d.1]
      change iterar 44 r+m*(a.g/m)=a.g
      rw [←c,Nat.mod_add_div]
    have g := al_origen f ((mismo _ _).mpr p) b
    rw [B,d.2] at g
    have j := le_antisymm t g.2
    have q : iterar 44 r=a.g := by
      rw [←c]
      unfold m
      rw [j,Nat.mod_eq_of_lt l]
    rw [q,j] at e
    have a1 := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^a.h) (Nat.add_left_cancel e)
    rw [a1]
    exact Nat.add_le_add_right (al_origen f p q).1 _
  have h := amortigua t l (by omega) e
  have j := Nat.mul_le_mul_left B h
  rw [Nat.mul_succ] at j
  omega

theorem mayor (f : a∈finales) (p : viajero w)
    (e : iterar 44 w=iterar 44 (a.w n)) : w≤a.w n := by
  let r := w%B
  let k := w/B
  have g : w=r+B*k := (Nat.mod_add_div _ _).symm
  have l : r<B := Nat.mod_lt _ (by decide)
  rw [(forma f n).2,g,B,(avanza r 44 2 k).1] at e
  rw [g,(forma f n).1]
  exact levanta f ((mismo r k).mp (by rwa [←g])) l e

end CodexBMayorPorPunto
#print axioms CodexBMayorPorPunto.forma
#print axioms CodexBMayorPorPunto.levanta
#print axioms CodexBMayorPorPunto.mayor
