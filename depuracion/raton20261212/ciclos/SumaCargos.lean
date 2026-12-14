/- Se cobra a lo sumo 65·19 por etiqueta, también si faltan posiciones
   intermedias. Los intervalos de etiquetas distintas pueden solaparse. -/
import CargosBajos
import BandasLog
namespace Camaleonas
open Salidas Finset

theorem suma_de_tres (x : ℕ) (hm : ∀ i, 2^71≤ iterar i x) (k r : ℕ) :
    ∑ i ∈ range (r*3), cargo (iterar (k+i) x) ≤ r*19 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,sum_range_add]
    have ht := tres_cargos (hm (k+r*3))
    have hg : (∑ i ∈ range 3, cargo (iterar (k+(r*3+i)) x)) ≤ 19 := by
      rw [show 3=2+1 by rfl,sum_range_succ,show 2=1+1 by rfl,sum_range_succ,sum_range_one]
      rw [Nat.add_zero,←Nat.add_assoc,←Nat.add_assoc,
        sumar (k+r*3) 1,sumar (k+r*3) 2]
      exact ht
    rw [Nat.succ_mul]
    exact Nat.add_le_add ih hg

def porMarca (marca : ℕ → ℕ) (n x r i : ℕ) :=
  if i<n ∧ iterar i x<2^130 ∧ marca i=r then cargo (iterar i x) else 0

theorem suma_marca {n x : ℕ} (ancho : ℕ) (marca : ℕ → ℕ)
    (hm : ∀ i, 2^71≤ iterar i x)
    (localiza : ∀ {i j}, Bajo n x i → Bajo n x j → i≤j → marca i=marca j → j < i+(ancho*3)) (r : ℕ) :
    ∑ i ∈ range n, porMarca marca n x r i ≤ ancho*19 := by
  classical
  let P := fun i => i<n ∧ iterar i x<2^130 ∧ marca i=r
  by_cases h : ∃ i, P i
  · let k := Nat.find h
    have hk : P k := Nat.find_spec h
    have ha : ∑ i ∈ range k, porMarca marca n x r i=0 := by
      apply sum_eq_zero
      intro i hi
      have hn : ¬P i := fun ht => (not_le.mpr (mem_range.mp hi)) (Nat.find_min' h ht)
      exact if_neg hn
    have hb : ∑ i ∈ range n, porMarca marca n x r (k+(ancho*3)+i)=0 := by
      apply sum_eq_zero
      intro i _
      apply if_neg
      rintro ⟨hl,hu,he⟩
      have hh := localiza (i:=k) (j:=k+(ancho*3)+i) ⟨hk.1,hk.2.1⟩
        ⟨hl,hu⟩ (by omega) (hk.2.2.trans he.symm)
      omega
    have hc : ∑ i ∈ range (ancho*3), porMarca marca n x r (k+i) ≤ ancho*19 := by
      apply le_trans _ (suma_de_tres x hm k ancho)
      apply sum_le_sum
      intro i _
      unfold porMarca
      split <;> omega
    have hh : ∑ i ∈ range n, porMarca marca n x r i ≤ ∑ i ∈ range (k+(ancho*3)+n), porMarca marca n x r i :=
      sum_le_sum_of_subset (range_mono (by omega))
    rw [sum_range_add,hb,sum_range_add,ha] at hh
    omega
  have hz : ∑ i ∈ range n, porMarca marca n x r i=0 :=
    sum_eq_zero fun i _ => if_neg (fun hi => h ⟨i,hi⟩)
  omega

theorem suma_por_marcas {n x total : ℕ} (ancho : ℕ) (marca : ℕ → ℕ)
    (hm : ∀ i, 2^71≤ iterar i x)
    (localiza : ∀ {i j}, Bajo n x i → Bajo n x j → i≤j → marca i=marca j → j < i+(ancho*3))
    (limita : ∀ {i}, Bajo n x i → marca i<total) :
    ∑ i ∈ range n, cargo (iterar i x) ≤ total * (ancho*19) := by
  have hs (i : ℕ) (hi : i ∈ range n) :
      cargo (iterar i x) = ∑ r ∈ range (total), porMarca marca n x r i := by
    have hl := mem_range.mp hi
    by_cases hv : iterar i x<2^130
    · have hc := limita (i:=i) ⟨hl,hv⟩
      simp only [porMarca,hl,hv,true_and]
      rw [sum_ite_eq_of_mem _ _ (fun _ => cargo (iterar i x)) (mem_range.mpr hc)]
    simp only [porMarca,hv,false_and,and_false,↓reduceIte,sum_const_zero]
    exact cargo_nulo (Nat.le_of_not_gt hv)
  rw [sum_congr rfl hs,sum_comm]
  have h := sum_le_sum (s:=range (total)) (fun r _ => suma_marca ancho marca hm localiza r)
  simpa using h

def porClase (n x y r i : ℕ) := porMarca (etiqueta n x y) n x r i

theorem suma_clase {n x y : ℕ} (hr : Rotacion n x y) (hd : desacuerdos n x y≤80)
    (hx : x<2^129) (hm : ∀ i, 2^71≤ iterar i x) (r : ℕ) :
    ∑ i ∈ range n, porClase n x y r i ≤ 65*19 :=
  suma_marca 65 _ hm (fun hi hj hij he => misma_etiqueta hr hd hx hi hj hij he) r

theorem suma_cargos {n x y : ℕ} (hr : Rotacion n x y) (hd : desacuerdos n x y≤80)
    (hx : x<2^129) (hm : ∀ i, 2^71≤ iterar i x) :
    ∑ i ∈ range n, cargo (iterar i x) ≤ cupo n * (65*19) :=
  suma_por_marcas 65 (etiqueta n x y) hm (fun hi hj hij he => misma_etiqueta hr hd hx hi hj hij he)
    (fun hi => etiqueta_menor hd hi)

#print axioms suma_de_tres
#print axioms suma_clase
#print axioms suma_cargos
end Camaleonas
