import CodexBTablaCuarentaYTres

/- Codex B · Número mínimo de plantillas si se exige contestar
   conjuntamente la pregunta antigua y la de R84. -/
namespace CodexBCuarentaYTres
open CodexBArranque (Padre P)
open CodexBRedDeOmar (Minima)
open CodexBMinimoDePatrones (Representa clasifica)
open CodexBTablaCuarentaYTres (firma lista datos cuenta unica cubre)
open CodexBDosPruebasParaTodos (basta)
open CodexBCuentaDeImpares (lee)
open CodexBPatronPropio (Identicos)
open CodexBTablaDePatrones (modelo)
open CodexBVeredictoPorPadre (uno)
attribute [local irreducible] QuinceMenos.pendientes lista modelo uno
variable {r s i j k : ℕ}

def Juntas (b : Prop) (f : ℕ → Prop) (r d : ℕ) :=
  (b ↔ basta r 1) ∧ Representa f r d

theorem criterio (p : Padre r) (q : Padre s) :
    firma r=firma s ↔ (∃ d, Identicos r s d) ∧ (basta r 1 ↔ basta s 1) := by
  rw [clasifica p q,lee p,lee q,←Bool.eq_iff_iff]
  simp only [firma,Prod.mk.injEq]

theorem orden {f : ℕ → Prop} (a : Representa f r i) (b : Representa f s j)
    (l : j ≤ i) : Identicos r s (i-j) := by
  intro t
  rw [a,b,show t+(i-j)+j=t+i by omega]

theorem iguales {f : ℕ → Prop} {b : Prop} (p : r∈lista) (q : s∈lista)
    (u : Juntas b f r i) (v : Juntas b f s j) : r=s := by
  apply unica p q
  rcases le_total j i with l|l
  · exact (criterio (datos p).1 (datos q).1).mpr
      ⟨⟨_,orden u.2 v.2 l⟩,u.1.symm.trans v.1⟩
  exact ((criterio (datos q).1 (datos p).1).mpr
    ⟨⟨_,orden v.2 u.2 l⟩,v.1.symm.trans u.1⟩).symm

theorem cardinal : lista.toFinset.card=43 :=
  (List.toFinset_card_of_nodup (List.Nodup.of_map firma cuenta.2)).trans cuenta.1

theorem inferior (b : Fin k → Prop) (f : Fin k → ℕ → Prop)
    (h : ∀ r, Padre r → ∃ m d, Juntas (b m) (f m) r d) : 43≤k := by
  have t (r : ↥lista.toFinset) : ∃ m d, Juntas (b m) (f m) r.val d :=
    h _ (datos (List.mem_toFinset.mp r.property)).1
  choose m d u using t
  have g : Function.Injective m := by
    intro r s e
    have w := u r
    rw [e] at w
    exact Subtype.ext (iguales (List.mem_toFinset.mp r.property)
      (List.mem_toFinset.mp s.property) w (u s))
  have v := Fintype.card_le_of_injective m g
  rwa [Fintype.card_coe,Fintype.card_fin,cardinal] at v

theorem superior : ∃ (b : Fin 43 → Prop) (f : Fin 43 → ℕ → Prop),
    ∀ r, Padre r → ∃ m d, Juntas (b m) (f m) r d := by
  let E : Fin 43 ≃ ↥lista.toFinset :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,cardinal])
  refine ⟨fun m=>basta (E m).val 1,fun m t=>Minima (P (E m).val t),fun r p=>?_⟩
  obtain ⟨s,h,e⟩ := cubre p
  obtain ⟨⟨d,v⟩,g⟩ := (criterio p (datos h).1).mp e.symm
  let z : ↥lista.toFinset := ⟨s,List.mem_toFinset.mpr h⟩
  refine ⟨E.symm z,d,?_,?_⟩
  · change basta (E (E.symm z)).val 1 ↔ basta r 1
    rw [E.apply_symm_apply];exact g.symm
  change Identicos r (E (E.symm z)).val d
  rw [E.apply_symm_apply]
  exact v

theorem minimo : IsLeast {k : ℕ | ∃ (b : Fin k → Prop) (f : Fin k → ℕ → Prop),
    ∀ r, Padre r → ∃ m d, Juntas (b m) (f m) r d} 43 :=
  ⟨superior,fun _ ⟨b,f,t⟩=>inferior b f t⟩

end CodexBCuarentaYTres
#print axioms CodexBCuarentaYTres.criterio
#print axioms CodexBCuarentaYTres.inferior
#print axioms CodexBCuarentaYTres.superior
#print axioms CodexBCuarentaYTres.minimo
