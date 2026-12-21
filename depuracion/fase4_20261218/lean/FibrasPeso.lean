import CorreccionMedia

/- Se guarda el peso junto con la imagen. El coste se suma sobre
   enteros fuente, también si no forman el intervalo entero. -/
namespace FibrasPeso
open Salidas Reinicios Cota Finset CorreccionMedia
variable {m w y a t : ℕ} {s : Finset ℕ}

def marca (m x : ℕ) : ℕ × ℕ := (peso m x,iterar m x)

theorem extremo (h : ∀ i∈s, t < i ∧ marca m (a+i) = marca m (a+t)) :
    factor m (a+t) * #s ≤ resto m (a+t) := by
  rw [mul_comm,←Nat.le_div_iff_mul_le (by unfold CorreccionMedia.factor; positivity)]
  have u : s ⊆ Ioc t (t + resto m (a+t) / factor m (a+t)) := by
    intro i hi
    obtain ⟨e,g⟩ := h i hi
    have l : factor m (a+i) = factor m (a+t) :=
      congrArg (fun z : ℕ × ℕ => 3^z.1) g
    have v : iterar m (a+i) = iterar m (a+t) := congrArg Prod.snd g
    have j := afin m (a+i)
    rw [l,v,←afin m (a+t)] at j
    apply mem_Ioc.mpr
    refine ⟨e,?_⟩
    have r : i-t ≤ resto m (a+t) / factor m (a+t) := by
      rw [Nat.le_div_iff_mul_le (by unfold CorreccionMedia.factor; positivity),mul_comm]
      have f := Nat.mul_add (factor m (a+t)) (a+t) (i-t)
      rw [show a+t+(i-t)=a+i by omega] at f
      omega
    omega
  simpa only [Nat.card_Ioc,Nat.add_sub_cancel_left] using card_le_card u

theorem cuadrado (h : ∀ i∈s, marca m (a+i)=(w,y)) :
    3^w * (#s)^2 ≤ ∑ i∈s, coste m (a+i) := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert t s lt ih =>
    have nt : t∉s := fun f => (lt t f).false
    have e := h t (mem_insert_self _ _)
    have p : ∀ i∈s, marca m (a+i)=(w,y) := fun i hi => h _ (mem_insert_of_mem hi)
    have b := extremo (s:=s) (a:=a) (m:=m) (t:=t)
      (fun i hi => ⟨lt _ hi,(p _ hi).trans e.symm⟩)
    have f : factor m (a+t)=3^w := congrArg (fun z : ℕ × ℕ => 3^z.1) e
    rw [f] at b
    rw [card_insert_of_notMem nt,sum_insert nt,coste,f]
    calc
      _ = 3^w + 2*(3^w * #s) + 3^w * (#s)^2 := by ring
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 b) _) (ih p)

def fibra (m a : ℕ) (s : Finset ℕ) (z : ℕ × ℕ) :=
  s.filter (fun i => marca m (a+i)=z)

theorem momento {u : Finset (ℕ × ℕ)} (hs : s ⊆ range (2^m))
    (h : ∀ i∈s, marca m (a+i)∈u) :
    2 * (∑ z∈u, 3^z.1 * (#(fibra m a s z))^2) ≤ (m+2)*4^m := by
  rw [←CorreccionMedia.total m a]
  apply Nat.mul_le_mul_left
  apply le_trans _ (Finset.sum_le_sum_of_subset hs)
  rw [←sum_fiberwise_of_maps_to h]
  apply sum_le_sum
  rintro ⟨w,y⟩ _
  exact cuadrado (s:=fibra m a s (w,y)) (fun _ hi => (mem_filter.mp hi).2)

theorem retroceso {u : Finset (ℕ × ℕ)} (hs : s ⊆ range (2^m))
    (h : ∀ i∈s, marca m (a+i)∈u) :
    2 * 3^m * (#s)^2 ≤ (m+2)*4^m * ∑ z∈u, 3^(m-z.1) := by
  let k := fun z => #(fibra m a s z)
  have c : (∑ z∈u, k z) = #s := by
    have b := sum_fiberwise_of_maps_to h (fun _ => (1:ℕ))
    simpa [k,fibra] using b
  have eq (z : ℕ × ℕ) (_ : z∈u) :
      (3^m*k z)^2 = (3^z.1 * k z ^ 2) * (3^m * 3^(m-z.1)) := by
    by_cases hz : z.1 ≤ m
    · have e : 3^z.1 * 3^(m-z.1) = 3^m := by rw [←pow_add,Nat.add_sub_of_le hz]
      calc
        _ = 3^m * 3^m * k z^2 := by ring
        _ = (3^z.1 * 3^(m-z.1)) * 3^m * k z^2 := by rw [e]
        _ = _ := by ring
    · have e : k z = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        intro i hi
        have d : peso m (a+i)=z.1 := congrArg Prod.fst (mem_filter.mp hi).2
        exact hz (d ▸ tope m (a+i))
      simp [e]
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul u
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) (fun z hz => (eq z hz).le)
  rw [←mul_sum,c,←mul_sum] at cs
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^m)
  calc
    _ = 2 * (3^m * #s)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 cs
    _ = (2 * ∑ z∈u, 3^z.1 * k z ^ 2) * (3^m * ∑ z∈u, 3^(m-z.1)) := by ring
    _ ≤ (m+2)*4^m * (3^m * ∑ z∈u, 3^(m-z.1)) := Nat.mul_le_mul_right _ (momento hs h)
    _ = _ := by ring

end FibrasPeso

#print axioms FibrasPeso.extremo
#print axioms FibrasPeso.cuadrado
#print axioms FibrasPeso.momento
#print axioms FibrasPeso.retroceso
