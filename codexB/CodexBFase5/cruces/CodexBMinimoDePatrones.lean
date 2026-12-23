import CodexBSeparaLosModelos
import CodexBDosTachaduras

/- Codex B · El mínimo es 39, aun si las secuencias elegidas no
   proceden de padres. Clasificación exacta de los cambios válidos. -/
namespace CodexBMinimoDePatrones
open CodexBArranque CodexBPatronPropio CodexBCortesPorPadre
open CodexBSeparaLosModelos CodexBTreintaYNueve CodexBTablaDePatrones
open CodexBRecuperaLaEntrada CodexBRedDeOmar
attribute [local irreducible] QuinceMenos.pendientes modelos modelo
variable {r s u d i j k : ℕ}

def Representa (f : ℕ → Prop) (r d : ℕ) := ∀ t, Minima (P r t) ↔ f (t+d)

theorem mismo {f : ℕ → Prop} (a : r∈modelos) (b : s∈modelos)
    (h : Representa f r i) (l : Representa f s j) (g : j ≤ i) : r=s := by
  apply unicos a b (d:=i-j)
  intro t
  rw [h,l,show t+(i-j)+j=t+i by omega]

theorem inferior (f : Fin k → ℕ → Prop)
    (p : ∀ r, Padre r → ∃ m d, Representa (f m) r d) : 39≤k := by
  let A := modelos.toFinset
  have val : A.card=39 :=
    (List.toFinset_card_of_nodup CodexBTablaDePatrones.cuenta.2).trans
      CodexBTablaDePatrones.cuenta.1
  have q (r : ↥A) : ∃ m d, Representa (f m) r.val d :=
    p _ (padre (List.mem_toFinset.mp r.property))
  choose m d v using q
  have hinj : Function.Injective m := by
    intro r s e
    have w := v r
    rw [e] at w
    have a := List.mem_toFinset.mp r.property
    have b := List.mem_toFinset.mp s.property
    apply Subtype.ext
    rcases Nat.le_total (d s) (d r) with h|h
    · exact mismo a b w (v s) h
    exact (mismo b a (v s) w h).symm
  have g := Fintype.card_le_of_injective m hinj
  rwa [Fintype.card_coe,Fintype.card_fin,val] at g

theorem superior : ∃ f : Fin 39 → ℕ → Prop, ∀ r, Padre r →
    ∃ m d, Representa (f m) r d := by
  let E : Fin 39 ≃ ↥modelos.toFinset :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,
      List.toFinset_card_of_nodup CodexBTablaDePatrones.cuenta.2,CodexBTablaDePatrones.cuenta.1])
  refine ⟨fun m t=>Minima (P (E m).val t),fun r p=>?_⟩
  obtain ⟨h,_,d,_,v⟩ := representado p
  let z : ↥modelos.toFinset := ⟨_,List.mem_toFinset.mpr h⟩
  exact ⟨E.symm z,d,by change Identicos r (E (E.symm z)).val d;rw [E.apply_symm_apply];exact v⟩

theorem minimo : IsLeast {k : ℕ | ∃ f : Fin k → ℕ → Prop, ∀ r, Padre r →
    ∃ m d, Representa (f m) r d} 39 :=
  ⟨superior,fun _ ⟨f,h⟩=>inferior f h⟩

theorem clasifica (p : Padre r) (q : Padre s) :
    (∃ d, Identicos r s d) ↔ modelo r=modelo s := by
  obtain ⟨a,g,i,_,f⟩ := representado p
  obtain ⟨b,l,j,_,h⟩ := representado q
  constructor
  · rintro ⟨d,u⟩
    obtain ⟨_,v⟩ := inversa g f
    exact unicos a b (compone (compone v u) h)
  intro e
  obtain ⟨_,v⟩ := inversa l h
  rw [e] at f
  exact ⟨_,compone f v⟩

theorem unica (p : Padre r) (q : Padre s) (a : Identicos r s i) (b : Identicos r s j) :
    i ≡ j [MOD periodo r] := by
  obtain ⟨k,h⟩ := inversa q a
  have u : i+k ≡ 0 [MOD periodo r] :=
    Nat.modEq_zero_iff_dvd.mpr ((CodexBPeriodoPropio.exacto p).mp (compone a h))
  have v : j+k ≡ 0 [MOD periodo r] :=
    Nat.modEq_zero_iff_dvd.mpr ((CodexBPeriodoPropio.exacto p).mp (compone b h))
  exact (u.trans v.symm).add_right_cancel' k

theorem exacta (p : Padre r) (a : Padre u) (f : Identicos r u i)
    (g : Identicos s u j) : Identicos r s d ↔ i ≡ d+j [MOD periodo r] := by
  refine ⟨fun h=>unica p a f (compone h g),fun h t=>?_⟩
  rw [f,g,add_assoc]
  rw [igual p a f] at h
  exact CodexBPeriodoPorPadre.congruente a (h.add_left _)

end CodexBMinimoDePatrones
#print axioms CodexBMinimoDePatrones.inferior
#print axioms CodexBMinimoDePatrones.superior
#print axioms CodexBMinimoDePatrones.minimo
#print axioms CodexBMinimoDePatrones.clasifica
#print axioms CodexBMinimoDePatrones.unica
#print axioms CodexBMinimoDePatrones.exacta
