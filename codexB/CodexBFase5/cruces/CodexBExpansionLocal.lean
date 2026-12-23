import CodexBCertificaExpansion

/- Codex B · Subred conservadora. Se retiran los diecisiete
   restos completos a nueve tritos, aunque sólo una parte sea
   realmente crítica. Los demás tienen una visita entre 16 y 43. -/
namespace CodexBExpansionLocal
open CodexBTablaDeExpansion
open CodexBArbolDeClases (entre)
open CodexBCortesCriticos (entre_fechas)
attribute [local irreducible] pasos altura mascara CodexBClasesCriticas.clases
variable {x z v : ℕ}

def bueno (x : ℕ) := permite (x%19683)=true
instance (x : ℕ) : Decidable (bueno x) := by unfold bueno;infer_instance
def toma (f : ℕ → ℕ) (x : ℕ) := habil f (x%19683)
def otra (f : ℕ → ℕ) (x : ℕ) :=
  if x%3=2 then toma f ((2*x-1)/3) else 0

theorem sirve (h : bueno x) : x%3≠0 ∧ entre x := by
  rw [bueno,permite,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',
    Nat.mod_mod_of_dvd _ (show 3∣19683 by decide)] at h
  refine ⟨h.1,?_⟩
  by_contra g
  obtain ⟨a,l,e⟩ := (entre_fechas h.1).mp g
  have b := List.all_eq_true.mp CodexBClasesCriticas.tritos _ l
  rw [Bool.and_eq_true,decide_eq_true_eq] at b
  have j := List.all_eq_true.mp clases _ l
  have d : 19683∣3^a.2 := pow_dvd_pow 3 (show 9≤a.2 by have := b.1.1;omega)
  rw [←e,Nat.mod_mod_of_dvd _ d,h.2] at j
  contradiction

theorem tercera (f : ℕ → ℕ) (x : ℕ) : impar f (x%19683) ≤ otra f x := by
  rw [impar,otra,Nat.mod_mod_of_dvd _ (show 3∣19683 by decide)]
  by_cases l : x%3=2
  · rw [ite_eq_left l,ite_eq_left l,toma,peor]
    let u := (2*x-1)/3%19683
    let v := (2*(x%19683)-1)/3%6561
    change min (habil f v) (min (habil f (v+6561)) (habil f (v+13122))) ≤ habil f u
    have e : u=v ∨ u=v+6561 ∨ u=v+13122 := by unfold u v;omega
    rcases e with e|e|e
    · rw [e];exact min_le_left _ _
    · rw [e];exact (min_le_right _ _).trans (min_le_left _ _)
    rw [e];exact (min_le_right _ _).trans (min_le_right _ _)
  rw [ite_eq_right l,ite_eq_right l]

theorem reglas (a : x%3≠0) :
    250≤pasos (x%19683) ∧ pasos (x%19683)≤1000 ∧
    1250≤altura (x%19683) ∧ altura (x%19683)≤50000 ∧
    13*pasos (x%19683) ≤ 10*(toma pasos (2*x)+otra pasos x) ∧
    1005*altura (x%19683) ≤ 594*toma altura (2*x)+1355*otra altura x := by
  have h := CodexBCertificaExpansion.todas (Nat.mod_lt x (by decide : 0<19683))
  rw [vale,Bool.or_eq_true,beq_iff_eq,Nat.mod_mod_of_dvd _ (show 3∣19683 by decide),
    decide_eq_true_eq] at h
  obtain ⟨p,q,t,s,d,e⟩ := h.resolve_left a
  have u : 2*(x%19683)%19683=2*x%19683 := by omega
  rw [u] at d e
  exact ⟨p,q,t,s,d.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (tercera pasos x) _)),
    e.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (tercera altura x)) _)⟩

theorem lee (f : ℕ → ℕ) (x : ℕ) :
    toma f x = if bueno x then f (x%19683) else 0 := by rfl

end CodexBExpansionLocal
#print axioms CodexBExpansionLocal.sirve
#print axioms CodexBExpansionLocal.tercera
#print axioms CodexBExpansionLocal.reglas
