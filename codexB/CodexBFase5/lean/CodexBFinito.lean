import CodexBPermanencia

/- Codex B · Cálculo exacto a techo finito. El límite de iteraciones
   se demuestra por inyectividad del prefijo hasta la salida. -/
namespace CodexBFinito
open Salidas CodexBVisita CodexBPrimerExceso CodexBTechoFisico CodexBPermanencia
open CodexBFila
variable {x z i j d b y n : ℕ}

def busca (b : ℕ) : ℕ → ℕ → ℕ
  | 0, x => if b<x then x else 0
  | d+1, x => if b<x then x else busca b d (T x)
def salida (b x : ℕ) := busca b (b+1) x

theorem largo (p : b<iterar d x) (a : ∀ i<d, iterar i x≤b) : d≤b+1 := by
  have s : Set.InjOn (fun i=>iterar i x) (↑(Finset.range d) : Set ℕ) := by
    intro i hi j hj e
    have u := Finset.mem_range.mp hi
    have v := Finset.mem_range.mp hj
    have q {i j : ℕ} (h : i<j) (k : j<d) (g : iterar i x=iterar j x) : False := by
      have l := a (i+(d-j)) (by omega)
      rw [sumar,g,←sumar,show j+(d-j)=d by omega] at l
      omega
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (q h v e)
    · exact h
    exact False.elim (q h u e.symm)
  have r : (Finset.range d).image (fun i=>iterar i x) ⊆ Finset.range (b+1) := by
    intro w hw
    obtain ⟨i,l,rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (a i (Finset.mem_range.mp l)))
  have t := Finset.card_le_card r
  rwa [Finset.card_image_of_injOn s,Finset.card_range,Finset.card_range] at t

theorem hallado (p : b<iterar i x) (a : ∀ j<i, iterar j x≤b) (e : i≤d) :
    busca b d x=iterar i x := by
  induction i generalizing d x with
  | zero =>
    change b<x at p
    cases d <;> rw [busca,ite_eq_left p] <;> rfl
  | succ i ih =>
    cases d with
    | zero => omega
    | succ d =>
      have k : x≤b := a 0 (by omega)
      rw [busca,ite_eq_right k.not_gt]
      exact ih (x:=T x) p (fun j r=>a (j+1) (by omega)) (by omega)

theorem correcto (k : b<busca b d x) : Sale b x (busca b d x) := by
  induction d generalizing x with
  | zero =>
    rw [busca] at k ⊢
    split_ifs at * <;> first | exact Sale.fuera (by omega) | omega
  | succ d ih =>
    rw [busca] at k ⊢
    split_ifs at *
    · exact Sale.fuera (by omega)
    exact Sale.dentro (by omega) (ih k)

theorem sale_iff : Sale b x y ↔ b<salida b x ∧ salida b x=y := by
  constructor
  · intro r
    have p := CodexBPrimerExceso.mayor r
    obtain ⟨i,e,s⟩ := hasta r
    rw [←e] at p ⊢
    rw [salida,hallado p s (largo p s)]
    exact ⟨p,rfl⟩
  rintro ⟨h,rfl⟩
  exact correcto h

instance (b x y : ℕ) : Decidable (Sale b x y) :=
  decidable_of_iff _ sale_iff.symm

theorem activo_iff : Activo b x ↔
    (0<x ∧ x≤b ∧ b<salida b x ∧
      ∀ z ∈ Finset.range x, 0<z → ¬Sale b z (salida b x)) := by
  constructor
  · rintro ⟨y,p,l,r,t⟩
    obtain ⟨q,g⟩ := sale_iff.mp r
    exact ⟨p,l,q,fun z a c=>by rw [g];exact t z c (Finset.mem_range.mp a)⟩
  rintro ⟨p,l,r,t⟩
  exact ⟨salida b x,p,l,correcto r,fun z a c=>t z (Finset.mem_range.mpr c) a⟩

instance (b x : ℕ) : Decidable (Activo b x) :=
  decidable_of_iff _ activo_iff.symm
instance (n : ℕ) : Decidable (Fila n) := by unfold Fila;infer_instance
instance (n x : ℕ) : Decidable (Asocia n x) := by
  unfold Asocia SaleDeLista
  infer_instance

def candidatos (n : ℕ) := (Finset.range (2*n)).filter (Asocia n)
def G (n : ℕ) := ∑ x ∈ candidatos n, x

theorem unico_candidato (h : Asocia n x) : candidatos n={x} := by
  have a := bien h
  have p := a.1.1
  ext z
  simp only [candidatos,Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
  constructor
  · rintro ⟨_,j⟩
    exact funcion j h
  rintro rfl
  exact ⟨by omega,h⟩

theorem asociado (a : Fila n) : Asocia n (G n) := by
  obtain ⟨x,h,_⟩ := alta a
  rw [G,unico_candidato h,Finset.sum_singleton]
  exact h

theorem aplica (a : Fila n) : G n=x ↔ Asocia n x :=
  ⟨fun e=>e ▸ asociado a,funcion (asociado a)⟩

theorem inyectiva {m : ℕ} (a : Fila n) (k : Fila m) (e : G n=G m) : n=m :=
  CodexBPermanencia.inyectiva ((aplica a).mp e) (asociado k)

theorem misma_imagen (p : Admite x) :
    (∃ n, Fila n ∧ G n=x) ↔ (∃ n, Fila n ∧ CodexBFila.mayor n=x) := by
  rw [←CodexBPermanencia.misma_imagen p]
  exact ⟨fun ⟨n,h,k⟩=>⟨n,(aplica h).mp k⟩,fun ⟨n,h⟩=>⟨n,h.1,(aplica h.1).mpr h⟩⟩

theorem lista_iff (p : Admite x) (h : x≤b) :
    Activo b x ↔ ¬∃ n, Fila n ∧ 2*n≤b ∧ G n=x := by
  rw [activa_iff p h]
  exact not_congr ⟨fun ⟨n,k,a⟩=>⟨n,a.1,k,(aplica a.1).mpr a⟩,
    fun ⟨n,k,l,r⟩=>⟨n,l,(aplica k).mp r⟩⟩

theorem contraste : G 1=1 ∧ G 4=3 ∧ G 7=9 ∧ G 10=13 ∧ G 13=7 := by
  decide +kernel

end CodexBFinito

#print axioms CodexBFinito.sale_iff
#print axioms CodexBFinito.activo_iff
#print axioms CodexBFinito.asociado
#print axioms CodexBFinito.inyectiva
#print axioms CodexBFinito.misma_imagen
#print axioms CodexBFinito.lista_iff
#print axioms CodexBFinito.contraste
