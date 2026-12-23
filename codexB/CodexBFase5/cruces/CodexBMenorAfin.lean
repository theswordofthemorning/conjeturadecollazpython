import CodexBFiltroInverso

/- Codex B · La comparación con toda progresión que puede unirse
   con plazo acotado se reduce a un árbol inverso finito. Permite
   comprobar tanto el primer término como el paso. -/
namespace CodexBMenorAfin
open Salidas Reinicios CodexBPrecioInverso CodexBFiltroInverso
open CodexBReduccionClasica CodexBPendientesImpares
variable {m a w x y B z d b : ℕ}

def Minima (m a z w : ℕ) :=
  Clasica m a z (3^w) ∧ ∀ y B, 0<B → Clasica y B z (3^w) → m≤y ∧ a≤B

theorem identica (p : Odd b) :
    Clasica x (2^d*b) z (3^w) ↔ iterar d x=z ∧ 3^peso d x*b=3^w := by
  have l : Odd ((3:ℕ)^w) := (by decide : Odd (3:ℕ)).pow
  have e := clasica (d:=d) (x:=x) (y:=z) (e:=0) p l
  simpa [forma,iterar,peso] using e

theorem inversa (v : 0<B) : Clasica x B z (3^w) ↔
    ∃ d, iterar d x=z ∧ peso d x≤w ∧ B=2^d*3^(w-peso d x) := by
  constructor
  · intro h
    obtain ⟨d,b,p,rfl⟩ := Nat.exists_eq_two_pow_mul_odd v.ne'
    obtain ⟨g,r⟩ := (identica p).mp h
    have t : peso d x≤w :=
      (Nat.pow_dvd_pow_iff_le_right (by decide : 1<3)).mp ⟨b,r.symm⟩
    refine ⟨d,g,t,congrArg ((2:ℕ)^d*·) ?_⟩
    apply Nat.mul_left_cancel (by positivity : 0<3^peso d x)
    rw [r,←pow_add,Nat.add_sub_of_le t]
  rintro ⟨d,g,t,rfl⟩
  apply (identica ((by decide : Odd (3:ℕ)).pow)).mpr
  exact ⟨g,by rw [←pow_add,Nat.add_sub_of_le t]⟩

theorem todas :
    (∀ y B, 0<B → Clasica y B z (3^w) → m≤y ∧ a≤B) ↔ Domina m a 0 w z := by
  constructor
  · intro f d x g p
    rw [zero_add]
    have h : 0<2^d*3^(w-peso d x) := by positivity
    exact f _ _ h ((inversa h).mpr ⟨d,g,p,rfl⟩)
  intro h y B v e
  obtain ⟨d,g,p,rfl⟩ := (inversa v).mp e
  simpa only [zero_add] using h d y g p

theorem decide_minimo (g : Clasica m a z (3^w)) (l : m≤z ∧ a≤3^w) :
    Minima m a z w ↔ revisa m a (2*w) 0 w z=true := by
  rw [Minima,todas,exacto l]
  exact and_iff_right g

theorem por_fila (h : Minima m a z w) (p : 0<B) (g : Clasica y B z (3^w))
    (n : ℕ) : m+a*n≤y+B*n := by
  obtain ⟨u,v⟩ := h.2 y B p g
  exact Nat.add_le_add u (Nat.mul_le_mul_right n v)

end CodexBMenorAfin
#print axioms CodexBMenorAfin.identica
#print axioms CodexBMenorAfin.inversa
#print axioms CodexBMenorAfin.todas
#print axioms CodexBMenorAfin.decide_minimo
#print axioms CodexBMenorAfin.por_fila
