/- Una marca nueva por cada elemento de cualquier capa de peso sin ajuste. -/
import CapasMarcas

namespace Extensiones
open Salidas TresUnos PruebaM

def Inicial (m n : Nat) := ∀ i, 0<i → i<n → marca m i≠marca m n

theorem primera_marca (m n : Nat) (hn : 0<n) :
    ∃ j, 0<j ∧ j≤n ∧ Inicial m j ∧ marca m j=marca m n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : Inicial m n
    · exact ⟨n,hn,Nat.le_refl _,h,rfl⟩
    apply Classical.byContradiction
    intro hf
    apply h
    intro i hi hl he
    obtain ⟨j,hj,hk,hu,ht⟩ := ih i hl hi
    exact hf ⟨j,hj,by omega,hu,ht.trans he⟩

theorem periodo_marca {m i j : Nat} (he : marca m i=marca m j) :
    marca m (i+2^m)=marca m (j+2^m) := by
  simp only [marca,Prod.mk.injEq] at he ⊢
  have hi := ExponenteDoce.aplicar i m 1
  have hj := ExponenteDoce.aplicar j m 1
  simp only [Nat.mul_one] at hi hj
  have hp : peso m (U i)+2*i=peso m (U j)+2*j := by omega
  rw [hi.1,hj.1,he.1,hp,hi.2,hj.2]
  exact ⟨rfl,by omega⟩

theorem retroceder {m i : Nat} (h : Inicial m (i+2^m)) : Inicial m i := by
  intro j hj hl he
  have := Nat.two_pow_pos m
  exact h (j+2^m) (by omega) (by omega) (periodo_marca he)

def asignada (a m s t u : Nat) :=
  let q := (marca m (a+u)).2
  q=2*(a+t)+s ∨ q=2*(a+t+2^m)+s

theorem asignar (a m s t : Nat) (ha : 0<a) (ht : t<2^m) (hs : capaU a m s t=true) :
    ∃ u, u<2^m ∧ Inicial m (a+u) ∧ asignada a m s t u := by
  simp only [capaU,capa,decide_eq_true_eq] at hs
  obtain ⟨j,hj,hk,hf,he⟩ := primera_marca m (a+t+2^m) (by omega)
  have hp (x : Nat) : peso m (U (x+2^m))=peso m (U x) := by
    simpa only [Nat.mul_one] using (ExponenteDoce.aplicar x m 1).2
  have hq := congrArg Prod.snd he
  simp only [marca,hp,hs] at hq
  have := peso_le m (U j)
  have := Nat.lt_two_pow_self (n:=m)
  by_cases hu : j<a+2^m
  · refine ⟨j-a,by omega,?_,?_⟩
    · rwa [show a+(j-a)=j by omega]
    simp only [asignada,marca,show a+(j-a)=j by omega]
    exact Or.inr hq
  obtain ⟨u,heq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hu)
  rw [show j=a+u+2^m by omega] at hf hq
  rw [hp] at hq
  refine ⟨u,by omega,retroceder hf,Or.inl ?_⟩
  simp only [marca]
  omega

theorem inyectar (R : Nat → Nat → Prop) (l k : List Nat) (hd : l.Nodup)
    (hc : ∀ t ∈ l, ∃ u ∈ k, R t u)
    (hi : ∀ t ∈ l, ∀ v ∈ l, ∀ u, R t u → R v u → t=v) : l.length≤k.length := by
  induction l generalizing k with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at hd
    obtain ⟨u,hu,hr⟩ := hc x (by simp)
    have hs : ∀ t ∈ l, ∃ v ∈ k.erase u, R t v := by
      intro t ht
      obtain ⟨v,hv,he⟩ := hc t (List.mem_cons_of_mem _ ht)
      have hn : v≠u := by
        rintro rfl
        have h := hi x (by simp) t (List.mem_cons_of_mem _ ht) v hr he
        exact hd.1 (h.symm ▸ ht)
      exact ⟨v,(List.mem_erase_of_ne hn).mpr hv,he⟩
    have hh := ih _ hd.2 hs (fun t ht v hv => hi t (List.mem_cons_of_mem _ ht)
      v (List.mem_cons_of_mem _ hv))
    rw [List.length_erase_of_mem hu] at hh
    have hp : k≠[] := by intro he; simp [he] at hu
    have hl := List.length_pos_iff.mpr hp
    rw [List.length_cons]
    omega

noncomputable def numero (a m : Nat) : Nat := by
  classical
  exact ((List.range (2^m)).filter (fun u => decide (Inicial m (a+u)))).length

theorem minimo_periodo (a m s : Nat) (ha : 0<a) : pascal m s ≤ numero a m := by
  classical
  rw [←por_periodo a, List.countP_eq_length_filter,numero]
  apply inyectar (asignada a m s)
  · exact List.nodup_range.sublist List.filter_sublist
  · intro t ht
    rw [List.mem_filter,List.mem_range] at ht
    obtain ⟨u,hu,hf,hp⟩ := asignar a m s t ha ht.1 ht.2
    exact ⟨u,by simp [hu,hf],hp⟩
  intro t ht v hv u he hf
  rw [List.mem_filter,List.mem_range] at ht hv
  unfold asignada at he hf
  dsimp only at he hf
  omega

theorem conservar {k m i j : Nat} (hk : k≤m) (he : marca k i=marca k j) :
    marca m i=marca m j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [marca,Prod.mk.injEq] at he ⊢
  rw [sumar,sumar k d (U j),InicioTernario.peso_suma,InicioTernario.peso_suma k d (U j),he.1]
  exact ⟨rfl,by omega⟩

theorem hueco (b m : Nat) (hb : 0<b) :
    ∃ j, 0<j ∧ j≤b ∧ 2*b≤2*j+m ∧ marca m j=marca m b ∧
      ∀ k, k≤m → Inicial k j := by
  obtain ⟨j,hj,hl,hi,he⟩ := primera_marca m b hb
  refine ⟨j,hj,hl,?_,he,?_⟩
  · have hh := congrArg Prod.snd he
    simp only [marca] at hh
    have := peso_le m (U j)
    omega
  exact fun _ hk i hp ht hu => hi i hp ht (conservar hk hu)

theorem sin_fin (n : Nat) :
    ∃ j, n<j ∧ j≤2*n+1 ∧ Nueva j := by
  obtain ⟨j,_,hl,ht,_,hh⟩ := hueco (2*n+1) (2*n+1) (by omega)
  exact ⟨j,by omega,hl,hh j hl⟩

#print axioms conservar
#print axioms hueco
#print axioms sin_fin
#print axioms primera_marca
#print axioms periodo_marca
#print axioms asignar
#print axioms minimo_periodo
end Extensiones
