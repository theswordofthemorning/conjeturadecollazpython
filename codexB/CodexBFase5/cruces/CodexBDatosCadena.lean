import CodexBCotasCadena

/- Codex B · El certificado usa sólo los extremos de cada tramo.
   Antes del último corte se conservan las restricciones y después
   del primero se conserva la existencia. -/
namespace CodexBDatosCadena
open Salidas Reinicios CodexBTrazo CodexBCotasCadena CodexBPrecioInverso
attribute [local irreducible] iterar T peso
variable {x r u p d j c z : ℕ} {f : ℕ → Bool}

def Origen (x j c u : ℕ) := Trazo (j+c+2) (peso j x+2) u (iterar j x)
def Ajuste (x c u : ℕ) := ∃ e ∈ codigos c, 9*u+15=2^(c+2)*x+e

theorem libre (h : Trazo d p x z) (l : 0<p) : z%3≠0 := by
  induction d generalizing z p with
  | zero =>
    have t := h.2
    rw [peso] at t
    omega
  | succ d ih =>
    rcases Nat.mod_two_eq_zero_or_one (iterar d x) with g|g
    · obtain ⟨a,b⟩ := par h.1 g
      have t := ih (p:=p) (z:=2*z) ⟨a,b.symm.trans h.2⟩ l
      omega
    exact (impar h.1 g).1 ▸ by omega

theorem correcta (h : acepta f d p z=true) (t : Trazo d p x z) : f x=true := by
  induction d generalizing p z with
  | zero =>
    obtain ⟨r,s⟩ := t
    rw [iterar] at r
    rw [peso] at s
    rw [←r,←s] at h
    exact h
  | succ d ih =>
    by_cases l : p=0
    · subst p
      rw [acepta,ite_eq_left rfl] at h
      rwa [(nulo _).mp t]
    rw [acepta,ite_eq_right l,ite_eq_right (libre t (by omega)),Bool.and_eq_true] at h
    rcases Nat.mod_two_eq_zero_or_one (iterar d x) with g|g
    · obtain ⟨a,b⟩ := par t.1 g
      have v := cota d x
      have e := b.symm.trans t.2
      have h₁ := h.1
      rw [Bool.or_eq_true,decide_eq_true_eq] at h₁
      exact ih (h₁.resolve_left (by omega)) ⟨a,e⟩
    obtain ⟨s,a,b⟩ := impar t.1 g
    have h₂ := h.2
    simp only [s,Bool.false_or,bne_self_eq_false] at h₂
    have := t.2
    exact ih h₂ ⟨a,by omega⟩

theorem extiende (v : Origen x j c u) (l : j≤d) : Origen x d c u := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
  unfold Origen Trazo
  rw [show j+s+c+2=j+c+2+s by omega,sumar (j+c+2),sumar j s x,
    Cota.sumaPeso (j+c+2),Cota.sumaPeso j s x,v.1,v.2]
  exact ⟨rfl,by omega⟩

theorem info (g : fila r=true) (l : j≤16) :
    ((j≠16 ∧ coste r j=coste r (j+1)) ∨ extremo r j (coste r j)=true) ∧
    (((j=0 ∧ r%3=0) ∨ (1<j ∧ coste r j=coste r (j-1))) ∨
        Origen r j (coste r j) (candidato r j (coste r j))) := by
  rw [fila,Bool.and_eq_true] at g
  have h := List.all_eq_true.mp g.2 j (List.mem_range.mpr (by omega))
  simp only [fecha,existe,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
    decide_eq_true_eq] at h
  exact h

theorem cotas (g : fila r=true) (l : j≤16) :
    Origen r j (coste r j) u → Ajuste r (coste r j) u := by
  have fin {k : ℕ} (v : extremo r k (coste r k)=true)
      (t : Origen r k (coste r k) u) : Ajuste r (coste r k) u := by
    have e := correcta v t
    simpa only [Ajuste,banda,List.any_eq_true,beq_iff_eq] using e
  induction l using Nat.decreasingInduction with
  | self => exact fin ((info g le_rfl).1.resolve_left (by simp))
  | of_succ j h ih =>
    rcases (info g (by omega : j≤16)).1 with ⟨_,e⟩|v
    · rw [e]
      exact fun t=>ih (extiende t (by omega))
    exact fin v

theorem uno (g : fila r=true) (l : j≤16) (a : 0<j ∨ r%3≠0) :
    ∃ u, Origen r j (coste r j) u := by
  induction j with
  | zero =>
    exact ⟨_,(info g l).2.resolve_left (by omega)⟩
  | succ j ih =>
    rcases (info g l).2 with (⟨h,_⟩|⟨h,v⟩)|e
    · omega
    · obtain ⟨u,t⟩ := ih (by omega) (.inl (by omega))
      rw [Nat.succ_sub_one] at v
      exact ⟨u,v.symm ▸ extiende t (by omega : j≤j+1)⟩
    exact ⟨_,e⟩

end CodexBDatosCadena
#print axioms CodexBDatosCadena.libre
#print axioms CodexBDatosCadena.correcta
#print axioms CodexBDatosCadena.extiende
#print axioms CodexBDatosCadena.cotas
#print axioms CodexBDatosCadena.uno
