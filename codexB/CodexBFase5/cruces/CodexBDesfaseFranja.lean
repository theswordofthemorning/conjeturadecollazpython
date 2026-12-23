import CodexBFranjaFase

/- Codex B · En el reloj T, por ancho fijo que tenga la franja en el
   nivel inferior, se producen desfases definitivos de suma divergente. -/
namespace CodexBDesfaseFranja
open Salidas CodexBFaseRaiz CodexBFranjaFase CodexBSincronia CodexBBalanceDoble
open CodexBVRepetidas CodexBPerdida IgualdadIdentitaria
variable {n R y : ℕ}

def Desfase (R n : ℕ) :=
  Franja R n ∧ fase (2*n+1)≠ -fase n

def SinSocio (R n : ℕ) :=
  ∀ y, y≤n+R → n≤y+R → ¬Coinciden (2*n+1) (2*y)

theorem localiza (h : Sale (Franja (2*R+2)) n) :
    ∃ t, t≤n+(R+1) ∧ n≤t+(R+1) ∧ Desfase R t := by
  obtain ⟨⟨l,v,p,g⟩,b⟩ := h
  obtain ⟨e,k,a⟩ : ∃ e≤1, ¬Franja (2*R+2) (2*n+e) := by
    rcases b with u|u
    · exact ⟨0,by decide,u⟩
    · exact ⟨1,le_rfl,u⟩
  have d : ∃ z, z≤2*n+e+(2*R+2) ∧ 2*n+e≤z+(2*R+2) ∧ fase z≠ -v := by
    by_contra! j
    exact a ⟨by omega,-v,by rwa [abs_neg],j⟩
  obtain ⟨z,s,t,u⟩ := d
  have w := g (z/2) (by omega) (by omega)
  rcases Nat.mod_two_eq_zero_or_one z with f|f
  · have q := alterna.1 (z/2)
    rw [show 2*(z/2)=z by omega,w] at q
    exact False.elim (u q)
  refine ⟨z/2,by omega,by omega,⟨by omega,v,p,fun x i j=>g x (by omega) (by omega)⟩,?_⟩
  rwa [show 2*(z/2)+1=z by omega,w]

theorem inevitable (R : ℕ) : ¬Raro (Desfase R) := by
  intro h
  apply CodexBFranjaFase.imposible (by omega : 0<2*R+2)
  exact cambio (hereda (proximidad h (R+1) (fun _ _ g=>localiza g)))

theorem separa (h : Desfase R n) : SinSocio R n := by
  intro y l k t
  have u := reloj t
  rw [alterna.1,iguales h.1 l k] at u
  exact h.2 u

theorem ningun_radio (R : ℕ) : ¬Raro (SinSocio R) :=
  fun h=>inevitable R (h.menor fun _ p=>separa p)

theorem impar (h : Desfase R n) (l : y≤n+R) (k : n≤y+R) (d : ℕ) :
    iterar (d+1) (2*n+1)≠iterar d y := by
  intro g
  apply separa h y l k
  refine ⟨d+1,g.trans ?_⟩
  change iterar d y=iterar d (T (2*y))
  rw [show T (2*y)=y by unfold T;split <;> omega]

theorem uve (n : ℕ) : Coinciden (V n) (2*n+1) := by
  refine ⟨1,?_⟩
  change T (V n)=T (2*n+1)
  unfold V T
  split_ifs <;> omega

theorem completa (h : Desfase R n) :
    R<n ∧ Identicos n 1 ∧ ∀ y, y≤n+R → n≤y+R →
      Identicos y 1 ∧ Coinciden n y ∧ ¬Coinciden (2*n+1) (2*y) ∧
      ¬Coinciden (V n) (2*y) := by
  refine ⟨h.1.1,centro h.1,?_⟩
  intro y l k
  have t := junta h.1 l k
  have v := separa h y l k
  refine ⟨?_,t,v,fun g=>v (CodexBFaseRaiz.trans (sim (uve _)) g)⟩
  obtain ⟨d,e⟩ := t
  exact identicos_trans ((CodexBIdentidad.shortcut _ _).mpr ⟨d,d,e.symm⟩) (centro h.1)

end CodexBDesfaseFranja
#print axioms CodexBDesfaseFranja.localiza
#print axioms CodexBDesfaseFranja.inevitable
#print axioms CodexBDesfaseFranja.ningun_radio
#print axioms CodexBDesfaseFranja.impar
#print axioms CodexBDesfaseFranja.completa
