import CodexBSincronia

/- Codex B · Al conservar un mínimo por cada grupo de igual
   reloj, el exceso es la suma de los recíprocos de los mínimos
   distintos de 1 y 2. La lista se construye con enteros. -/
namespace CodexBSumaSincrona
open Salidas Finset Filter Topology CodexBReglaV CodexBColaV CodexBMedidaV
open CodexBCancelarTotal CodexBCancelarV CodexBEntrada CodexBSincronia
open CodexBDefectoV IgualdadIdentitaria CodexBIdentidad
variable {n x y d : ℕ} {s : Finset ℕ}

theorem paridad (d : ℕ) : (iterar d 1=1 ∧ iterar d 2=2) ∨
    (iterar d 1=2 ∧ iterar d 2=1) := by
  induction d with
  | zero => exact .inl ⟨rfl,rfl⟩
  | succ d h =>
    rw [iterar,iterar,show T 1=2 by decide,show T 2=1 by decide]
    tauto

theorem unidos : Identicos x 1 ↔ Coinciden x 1 ∨ Coinciden x 2 := by
  constructor
  · intro g
    obtain ⟨d,e⟩ := llega uno g
    rcases paridad d with h|h
    · exact .inl ⟨d,e.trans h.1.symm⟩
    exact .inr ⟨d,e.trans h.2.symm⟩
  rintro (⟨d,h⟩|⟨d,h⟩)
  · exact (shortcut _ _).mpr ⟨d,d,h⟩
  exact (shortcut _ _).mpr ⟨d,d+1,h⟩

theorem extremos : Primero 1 ∧ Primero 2 := by
  refine ⟨⟨by decide,fun y h _=>h⟩,by decide,?_⟩
  rintro y h ⟨i,e⟩
  by_contra! t
  rw [show y=1 by omega] at e
  exact absurd (periodos dos uno e) (by decide)

theorem no_hay (g : Collatz) (p : Primero x) : x≤2 := by
  rcases unidos.mp ((llega_a_1_iff _).mp (g _ p.1)) with l|l
  · exact (p.2 _ (by decide) l).trans (by decide)
  exact p.2 _ (by decide) l

theorem compara : limite Cancela inversa≤limite Reloj inversa := by
  refine csSup_le ⟨_,{1,2},inicial,rfl⟩ ?_
  rintro _ ⟨s,t,rfl⟩
  exact debajo debil racional ⟨t.1,fun d=>fuerte.unica (t.2 d)⟩

open Classical in
noncomputable def base (n : ℕ) := (range n).filter Primero

theorem fija (g : ∀ x∈s, Primero x) : Fija Reloj s :=
  ⟨fun _ h=>(g _ h).1,fun i _ a _ b e=>
    le_antisymm ((g _ a).2 _ (g _ b).1 ⟨i,e⟩) ((g _ b).2 _ (g _ a).1 ⟨i,e.symm⟩)⟩

theorem representante (p : 0<x) : ∃ y, Primero y ∧ y≤x ∧ Coinciden x y := by
  classical
  have h : ∃ y, 0<y ∧ Coinciden x y := ⟨x,p,0,rfl⟩
  obtain ⟨g,l⟩ := Nat.find_spec h
  refine ⟨_,⟨g,?_⟩,Nat.find_min' h ⟨p,0,rfl⟩,l⟩
  rintro z u ⟨j,b⟩
  obtain ⟨i,e⟩ := l
  exact Nat.find_min' h ⟨u,max i j,(posterior e (le_max_left _ _)).trans
    (posterior b (le_max_right _ _))⟩

theorem recorta (g : Fija Reloj s) (t : ∀ x∈s, x<n) :
    valor inversa s≤valor inversa (base n) := by
  classical
  choose! f k using (fun x (h : x∈s)=>representante (g.1 x h))
  have v : Set.InjOn f s := by
    intro x p y q e
    obtain ⟨i,a⟩ := (k x p).2.2
    obtain ⟨j,b⟩ := (k y q).2.2
    exact g.2 (max i j) x p y q
      ((posterior a (le_max_left _ _)).trans ((congrArg (iterar _) e).trans
        (posterior b (le_max_right _ _)).symm))
  have f' : s.image f ⊆ base n := by
    intro z h
    obtain ⟨x,g,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_range.mpr ((k x g).2.1.trans_lt (t x g)),(k x g).1⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=inversa) f'
    (fun _ h _=>racional.no_neg _ (mem_filter.mp h).2.1))
  rw [sum_image v]
  exact sum_le_sum (fun x h=>one_div_le_one_div_of_le
    (by exact_mod_cast (k x h).1.1) (by exact_mod_cast (k x h).2.1))

theorem formula : Tendsto (fun n=>valor inversa (base n)) atTop (𝓝 (limite Reloj inversa)) := by
  classical
  apply tendsto_order.mpr
  constructor
  · intro r h
    obtain ⟨_,⟨s,g,rfl⟩,p⟩ := exists_lt_of_lt_csSup
      (show (valor inversa '' {s|Fija Reloj s}).Nonempty from
        ⟨_,∅,⟨by simp,debil.vacia⟩,rfl⟩) h
    obtain ⟨N,e⟩ := pronto g
    filter_upwards [eventually_ge_atTop (32^N)] with n l
    exact p.trans_le (recorta g (fun x f=>((e N le_rfl).1 x f).2.trans_le l))
  intro r h
  exact Eventually.of_forall fun _=>(debajo debil racional
    (fija (fun _ m=>(mem_filter.mp m).2))).trans_lt h

theorem criterio : Collatz ↔ limite Reloj inversa=3/2 := by
  constructor
  · intro h
    have k := formula
    have t : ∀ᶠ n in atTop, valor inversa (base n)=3/2 := by
      classical
      filter_upwards [eventually_ge_atTop 3] with n l
      have e : base n={1,2} := by
        ext x
        simp only [base,mem_filter,mem_range,mem_insert,mem_singleton]
        constructor
        · rintro ⟨_,p⟩
          have := no_hay h p
          have := p.1
          omega
        rintro (rfl|rfl)
        · exact ⟨by omega,extremos.1⟩
        exact ⟨by omega,extremos.2⟩
      rw [e]
      norm_num [valor,inversa]
    exact tendsto_nhds_unique k (tendsto_const_nhds.congr' (t.mono (fun _ h=>h.symm)))
  intro h
  rw [tres_medios]
  exact le_antisymm (compara.trans_eq h) (by simpa only [show inversa 1+inversa 2=3/2 by norm_num [inversa]] using cota racional)

end CodexBSumaSincrona

#print axioms CodexBSumaSincrona.compara
#print axioms CodexBSumaSincrona.representante
#print axioms CodexBSumaSincrona.formula
#print axioms CodexBSumaSincrona.criterio

