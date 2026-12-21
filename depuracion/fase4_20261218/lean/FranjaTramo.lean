import FranjaVisitas

/- Un certificado elige dos enteros por cada altura. Garantía para
   una unión de ciclos o para un tramo de valores distintos. -/
namespace FranjaTramo
open Salidas FranjaPalabras FranjaVisitas

def certifica (h b : Nat) (v : Nat → Nat) :=
  ∀ H≤h, 2^H-1≤v H ∨ ∃ k d, 1≤d ∧ d≤k ∧ k≤H ∧
    H*(v (H-k)+b) + v (H-d) + capas h H k d k 0 ≤ v H

variable {h b : Nat} {v : Nat → Nat}

theorem trivialidad (r : Red h) (i : Nat) : V r i ≤ 2^i-1 := by
  have a : V r i ≤ (List.range (2^i-1)).length := by
    apply inyectar _ _ (fun x => x-1) (r.distintos.sublist List.filter_sublist)
    · intro x hx
      simp at hx
      have :=(r.rango x hx.1).1
      simp
      omega
    intro x hx y hy e
    have u:=(r.rango _ (List.mem_filter.mp hx).1).1
    have t:=(r.rango _ (List.mem_filter.mp hy).1).1
    omega
  simpa using a

theorem aplicar (r : Red h) (c : certifica h b v) (p : cortes r≤b) :
    r.sitios.length ≤ v h := by
  have a : ∀ i≤h, V r i≤v i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      rcases c i hi with z|⟨k,d,hd,hk,ki,e⟩
      · exact Nat.le_trans (trivialidad r i) z
      have u:=ih (i-k) (by omega) (by omega)
      have t:=ih (i-d) (by omega) (by omega)
      exact Nat.le_trans (reducir r i k d ki hk)
        (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add
          (Nat.mul_le_mul_left i (Nat.add_le_add u p)) t) _) e)
  have e:=a h (Nat.le_refl _)
  unfold V cantidad at e
  have u : r.sitios.filter (fun x => x<2^h) = r.sitios :=
    List.filter_eq_self.mpr (fun x hx => decide_eq_true (r.rango x hx).2)
  rwa [u] at e

theorem ciclos (c : certifica h 0 v) (a : List Nat) (ha : a.Nodup)
    (rango : ∀ x∈a, 0<x ∧ x<2^h) (dentro : ∀ x∈a, T x∈a)
    (iny : ∀ x∈a, ∀ y∈a, T x=T y → x=y) :
    a.length ≤ v h := by
  let r : Red h := ⟨a,fun _ => true,ha,rango,fun x hx _ => dentro x hx,
    fun x hx _ y hy _ => iny x hx y hy⟩
  exact aplicar r c (by simp [cortes,cantidad,r])

theorem sin_repetir {a : List Nat} (na : a.Nodup) (f : Nat → Nat)
    (un : ∀ i∈a, ∀ j∈a, f i=f j → i=j) : (a.map f).Nodup := by
  induction a with
  | nil => simp
  | cons x a ih =>
    obtain ⟨n,r⟩:=List.nodup_cons.mp na
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih r (fun i hi j hj => un i (by simp [hi]) j (by simp [hj]))⟩
    intro e
    obtain ⟨y,hy,u⟩:=List.mem_map.mp e
    exact n ((un y (by simp [hy]) x (by simp) u) ▸ hy)

theorem tramo (c : certifica h 1 v) (x n : Nat)
    (rango : ∀ i<n, 0<iterar i x ∧ iterar i x<2^h)
    (un : ∀ i<n, ∀ j<n, iterar i x=iterar j x → i=j) :
    n ≤ v h := by
  let u:=fun i => iterar i x
  let a:=(List.range n).map u
  let z:=u (n-1)
  let f:=fun y => y != z
  have e (y : Nat) : y∈a ↔ ∃ i<n, u i=y := by simp [a]
  have q : a.Nodup := sin_repetir List.nodup_range u
    (fun i hi j hj => un i (List.mem_range.mp hi) j (List.mem_range.mp hj))
  have g : ∀ y∈a, 0<y ∧ y<2^h := by
    intro y hy
    obtain ⟨i,hi,rfl⟩:=(e y).mp hy
    exact rango i hi
  have seguir (i : Nat) (hi : i<n) (t : f (u i)) : i+1<n ∧ u (i+1)=T (u i) := by
    constructor
    · by_cases b : i=n-1
      · simp [f,b,z] at t
      omega
    unfold u
    rw [sumar i 1]
    rfl
  have s : ∀ y∈a, f y → T y∈a := by
    intro y hy t
    obtain ⟨i,hi,rfl⟩:=(e y).mp hy
    exact (e _).mpr ⟨i+1,seguir i hi t⟩
  have m : ∀ y∈a, f y → ∀ b∈a, f b → T y=T b → y=b := by
    intro y hy fy b hb fb t
    obtain ⟨i,hi,rfl⟩:=(e y).mp hy
    obtain ⟨j,hj,rfl⟩:=(e b).mp hb
    obtain ⟨p,k⟩:=seguir i hi fy
    obtain ⟨l,w⟩:=seguir j hj fb
    have ij:=un _ p _ l (k.trans (t.trans w.symm))
    exact congrArg u (by omega)
  let r : Red h:=⟨a,f,q,g,s,m⟩
  have b : cortes r≤1 := by
    have u' : cortes r ≤ [z].length := by
      apply inyectar _ _ id (r.distintos.sublist List.filter_sublist)
      · intro y hy
        simp [r,f] at hy
        simp [hy.2]
      exact fun _ _ _ _ e => e
    exact u'
  simpa [r,a] using aplicar r c b

#print axioms aplicar
#print axioms ciclos
#print axioms tramo

def acepta (h b : Nat) (tabla : Nat → Nat × Nat × Nat) (n : Nat) : Bool :=
  let (c,k,d):=tabla n
  if k=0 then 2^n-1≤c else
  1≤d && d≤k && k≤n && n*((tabla (n-k)).1+b)+(tabla (n-d)).1+capas h n k d k 0≤c

theorem controles (tabla : Nat → Nat × Nat × Nat)
    (p : ∀ n<h+1, acepta h b tabla n) : certifica h b (fun i => (tabla i).1) := by
  intro n hn
  have u:=p n (by omega)
  obtain ⟨c,k,d,e⟩ : ∃ c k d, tabla n=(c,k,d) := ⟨_,_,_,rfl⟩
  by_cases f : k=0
  · simp [acepta,e,f] at u
    left
    simpa [e] using u
  simp [acepta,e,f] at u
  right
  exact ⟨k,d,u.1.1.1,u.1.1.2,u.1.2,by simpa only [e] using u.2⟩

#print axioms controles
end FranjaTramo
