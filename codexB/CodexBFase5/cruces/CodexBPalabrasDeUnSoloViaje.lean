import CodexBMismoPrecioEnCadaSubfamilia

/- Codex B · R263. Contar factores en un solo recorrido.
   Argumento de Morse y Hedlund en la versión necesaria:
   si no hay más de n palabras de n símbolos, una longitud
   menor ya determina el siguiente símbolo. -/
namespace CodexBPalabrasDeUnSoloViaje
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (mantiene)
open CodexBCuatroCifrasYElExtremo (Igual cifra)
open CodexBFinDeLosTres (completo recorta)
open CodexBInduccionEnCincoLetras (Periodo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z n i j k : ℕ}
set_option maxHeartbeats 1550000

variable {α : Type} {v : α → ℕ}

def Amplia (v : α → ℕ) (n : ℕ) :=
  ∃ f : Fin (n+1) → α, ∀ i j, Igual (v (f i)) (v (f j)) n → i=j

def Sigue (v : α → ℕ) (n : ℕ) :=
  ∀ i j, Igual (v i) (v j) n → Igual (v i) (v j) (n+1)

def Muchas (x n : ℕ) := Amplia (fun i : ℕ=>U^[i] x) n
def Determina (x n : ℕ) := Sigue (fun i : ℕ=>U^[i] x) n

theorem acorta (h : Igual x y n) (l : k≤n) : Igual x y k := fun i t=>h i (by omega)
theorem junta (h : Igual x y n) (g : Igual y z n) : Igual x z n :=
  fun i l=>(h i l).trans (g i l)
theorem simetrica (h : Igual x y n) : Igual y x n := fun i l=>(h i l).symm

theorem crece (h : Amplia v n) (a : ¬Sigue v n) : Amplia v (n+1) := by
  obtain ⟨f,t⟩ := h
  have libres : ∃ r, ∀ i, ¬Igual (v r) (v (f i)) (n+1) := by
    by_contra! r
    apply a
    intro i j k
    obtain ⟨u,p⟩ := r i
    obtain ⟨w,q⟩ := r j
    have e := t u w (junta (simetrica (acorta p (by omega))) (junta k (acorta q (by omega))))
    subst w
    exact junta p (simetrica q)
  obtain ⟨s,g⟩ := libres
  let b : Fin (n+1+1) → α := Fin.cons s f
  refine ⟨b,?_⟩
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [b,Fin.cons_zero,Fin.cons_succ]
  · exact fun _=>trivial
  · exact fun a=>False.elim (g _ a)
  · exact fun a=>False.elim (g _ (simetrica a))
  exact fun a=>congrArg Fin.succ (t _ _ (acorta a (by omega)))

theorem estrecha [Nonempty α] (h : ¬Amplia v n) : ∃ k<n, Sigue v k := by
  by_contra! g
  apply h
  suffices ∀ a≤n, Amplia v a from this n le_rfl
  intro a
  induction a with
  | zero => exact fun _=>⟨fun _=>Classical.arbitrary α,fun i j _=>Fin.ext (by omega)⟩
  | succ a ih => exact fun l=>crece (ih (by omega)) (g a l)

theorem corta (h : ¬Muchas x n) : ∃ k<n, Determina x k :=
  estrecha (v:=fun i : ℕ=>U^[i] x) h

theorem par (h : ¬Muchas x n) :
    ∃ i j, i<j ∧ j≤n ∧ Igual (U^[i] x) (U^[j] x) n := by
  by_contra! a
  apply h
  refine ⟨Fin.val,fun i j g=>?_⟩
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with t|t|t
  · exact False.elim (a _ _ t (by omega) g)
  · exact t
  exact False.elim (a _ _ t (by omega) (simetrica g))

theorem fija (p : Sitio x) (h : Determina x k) (t : Igual (U^[i] x) (U^[j] x) k) :
    U^[i] x=U^[j] x := by
  have v (d : ℕ) : Igual (U^[d+i] x) (U^[d+j] x) k := by
    induction d with
    | zero => simpa only [zero_add] using t
    | succ d ih =>
      rw [Nat.succ_add,Nat.succ_add,Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact recorta (h _ _ ih)
  apply (completo (mantiene p i) (mantiene p j)).mp
  intro d
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply]
  exact h _ _ (v d) 0 (by omega)

theorem repite (p : Sitio x) (h : ¬Muchas x n) : Periodo x n := by
  obtain ⟨k,l,u⟩ := corta h
  obtain ⟨i,j,a,b,g⟩ := par h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le a.le
  refine ⟨i,d,by omega,by omega,?_⟩
  rw [←Function.iterate_add_apply,add_comm]
  exact (fija p u (acorta g l.le)).symm

end CodexBPalabrasDeUnSoloViaje
#print axioms CodexBPalabrasDeUnSoloViaje.crece
#print axioms CodexBPalabrasDeUnSoloViaje.estrecha
#print axioms CodexBPalabrasDeUnSoloViaje.corta
#print axioms CodexBPalabrasDeUnSoloViaje.par
#print axioms CodexBPalabrasDeUnSoloViaje.fija
#print axioms CodexBPalabrasDeUnSoloViaje.repite

