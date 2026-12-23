import CodexBDefectoV

/- Codex B · Un representante por destino cuando los relojes son
   iguales. La lista finita se obtiene conservando la primera
   aparición de cada destino en el orden natural de los orígenes. -/
namespace CodexBSincronia
open Salidas Finset CodexBReglaV CodexBColaV CodexBMedidaV CodexBCancelarV
open CodexBCancelarTotal CodexBEntrada CodexBDefectoV IgualdadIdentitaria
variable {s : Finset ℕ} {x y z i j d n : ℕ}

def Coinciden (x y : ℕ) := ∃ i, iterar i x=iterar i y
def Primero (x : ℕ) := 0<x ∧ ∀ y, 0<y → Coinciden x y → x≤y
def Sigue (d x : ℕ) := 0<x ∧ ∀ y<x, 0<y → iterar d x≠iterar d y
instance (d x : ℕ) : Decidable (Sigue d x) := by unfold Sigue;infer_instance

def lista (n : ℕ) := (range (32^n)).filter (Sigue (5*n))

theorem posterior (e : iterar i x=iterar i y) (l : i≤j) : iterar j x=iterar j y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [sumar,sumar,e]

theorem reduce (s : Sigue j x) (l : i≤j) : Sigue i x :=
  ⟨s.1,fun _ p q e=>s.2 _ p q (posterior e l)⟩

theorem eterno (x : ℕ) : Primero x ↔ ∀ d, Sigue d x := by
  constructor
  · exact fun p d=>⟨p.1,fun _ l q e=>l.not_ge (p.2 _ q ⟨d,e⟩)⟩
  intro s
  refine ⟨(s 0).1,?_⟩
  rintro y q ⟨i,e⟩
  exact le_of_not_gt (fun l=>(s i).2 _ l q e)

theorem minimo (p : 0<x) (d : ℕ) : ∃ y, Sigue d y ∧ y≤x ∧ iterar d x=iterar d y := by
  have h : ∃ y, 0<y ∧ iterar d x=iterar d y := ⟨_,p,rfl⟩
  obtain ⟨g,l⟩ := Nat.find_spec h
  exact ⟨Nat.find h,⟨g,fun _ t a f=>Nat.find_min h t ⟨a,l.trans f⟩⟩,
    Nat.find_min' h ⟨p,rfl⟩,l⟩

theorem igual (p : Sigue d x) (q : Sigue d y) (e : iterar d x=iterar d y) : x=y :=
  le_antisymm (le_of_not_gt (fun l=>p.2 y l q.1 e))
    (le_of_not_gt (fun l=>q.2 x l p.1 e.symm))

theorem apta (n : ℕ) : Apta Reloj n (lista n) :=
  ⟨fun _ h=>⟨(mem_filter.mp h).2.1,mem_range.mp (mem_filter.mp h).1⟩,
   fun _ h _ g=>igual (mem_filter.mp h).2 (mem_filter.mp g).2⟩

theorem compara (p : Apta Reloj n s) : valor inversa s≤valor inversa (lista n) := by
  classical
  choose! f g using (fun x (h : x∈s)=>minimo (p.1 x h).1 (5*n))
  have t : Set.InjOn f s := by
    intro x a y b e
    exact p.2 _ a _ b ((g x a).2.2.trans ((congrArg (iterar _) e).trans (g y b).2.2.symm))
  have u : s.image f⊆lista n := by
    intro z l
    obtain ⟨x,h,rfl⟩ := mem_image.mp l
    exact mem_filter.mpr ⟨mem_range.mpr ((g x h).2.1.trans_lt (p.1 x h).2),(g x h).1⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=inversa) u
    (fun _ h _=>racional.no_neg _ ((apta n).1 _ h).1))
  rw [sum_image t]
  exact sum_le_sum (fun x h=>one_div_le_one_div_of_le
    (by exact_mod_cast (g x h).1.1) (by exact_mod_cast (g x h).2.1))

theorem estricta {y : ℕ} (p : Apta Reloj n s) (h : x∈s)
    (l : 0<y) (r : y<x) (e : iterar (5*n) x=iterar (5*n) y) :
    ∃ t, Apta Reloj n t ∧ valor inversa s<valor inversa t := by
  classical
  let t := s.erase x
  have f : y∉s := fun q=>r.ne' (p.2 x h y q e)
  have g : y∉t := fun q=>f (mem_erase.mp q).2
  have k (a : ℕ) (q : a∈t) : iterar (5*n) y≠iterar (5*n) a := by
    intro u
    exact (mem_erase.mp q).1 (p.2 x h _ (mem_erase.mp q).2 (e.trans u)).symm
  refine ⟨insert y t,⟨?_,?_⟩,?_⟩
  · intro a q
    rcases mem_insert.mp q with rfl|q
    · exact ⟨l,r.trans (p.1 x h).2⟩
    exact p.1 a (mem_erase.mp q).2
  · intro a q b w u
    rcases mem_insert.mp q with q1|q1 <;> rcases mem_insert.mp w with w1|w1
    · exact q1.trans w1.symm
    · rw [q1] at u;exact absurd u (k _ w1)
    · rw [w1] at u;exact absurd u.symm (k _ q1)
    exact p.2 _ (mem_erase.mp q1).2 _ (mem_erase.mp w1).2 u
  unfold valor
  rw [sum_insert g,←add_sum_erase s inversa h]
  exact add_lt_add_left (one_div_lt_one_div_of_lt (by exact_mod_cast l)
    (by exact_mod_cast r)) _

theorem maximo (n : ℕ) : CodexBMedidaV.maximo Reloj inversa n=valor inversa (lista n) := by
  obtain ⟨s,h,g⟩ := testigo debil inversa n
  exact le_antisymm (g.trans_le (compara h)) (domina _ (apta n))

end CodexBSincronia

#print axioms CodexBSincronia.eterno
#print axioms CodexBSincronia.estricta
#print axioms CodexBSincronia.maximo

