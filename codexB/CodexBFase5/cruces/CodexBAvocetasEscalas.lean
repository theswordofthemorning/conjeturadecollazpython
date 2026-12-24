import CodexBAvocetasTriangulo

/- Codex B · R634 · Avocetas. Las potencias mixtas permiten tantas escalas cercanas como filas y dejan sitio para las dos listas de diferencias. -/
namespace CodexBAvocetasEscalas
open CodexBAvocetasDiferencias CodexBAvocetasEliminacion CodexBAvocetasTriangulo

def Mixta (s : ℕ) := ∃ k w : ℕ, s=2^k*3^w

def Preparadas (n m A : ℕ) (a : Escalas) :=
  Crece n a ∧ 2*(saltos n a).sum+3≤A ∧
  ∀ j≤n, ∃ s, Mixta s ∧ A≤s ∧ a j=s*m

variable {a : Escalas} {n m D A B : ℕ}

theorem producto {s t : ℕ} (u : Mixta s) (v : Mixta t) : Mixta (s*t) := by
  obtain ⟨i,j,rfl⟩ := u
  obtain ⟨k,w,rfl⟩ := v
  exact ⟨i+k,j+w,by rw [pow_add,pow_add];ring⟩

theorem acota (l : List ℕ) (h : ∀ z∈l, z≤D) : l.sum ≤ l.length*D := by
  induction l with
  | nil => simp
  | cons z l ih =>
    have g := h z (by simp)
    have p := ih (fun k b=>h k (by simp [b]))
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem ancho (n : ℕ) (g : ∀ j≤n, B ≤ a j ∧ a j ≤ B+D) :
    (saltos n a).sum≤n*n*D := by
  induction n generalizing a with
  | zero => simp [saltos]
  | succ n ih =>
    have u : (primer n a).sum≤(n+1)*D := by
      have h : (primer n a).length=n+1 := by simp [primer]
      rw [←h]
      apply acota
      intro z t
      obtain ⟨j,p,rfl⟩ := List.mem_map.mp t
      have v := List.mem_range.mp p
      have e := (g (j+1) (by omega)).2
      have w := (g 0 (by omega)).1
      omega
    have f := ih (a:=sigue a) (fun j t=>g (j+1) (by omega))
    rw [saltos,List.sum_append,show (n+1)*(n+1)*D=n*n*D+(n+1)*D+n*D by ring]
    omega

theorem denominador (w : ℕ → ℕ) (n : ℕ) : ∃ W, ∀ i≤n, w i ≤ W := by
  induction n with
  | zero => exact ⟨w 0,fun i t=>by rw [show i=0 by omega]⟩
  | succ n ih =>
    obtain ⟨W,h⟩ := ih
    refine ⟨max W (w (n+1)),fun i t=>?_⟩
    by_cases a : i≤n
    · exact (h _ a).trans (le_max_left ..)
    rw [show i=n+1 by omega]
    exact le_max_right ..

theorem serie (p : 0<A) (n : ℕ) :
    ∃ S>0, ∃ b : Escalas, ∀ j≤n, Mixta (b j) ∧ (A+j)*S<b j ∧ b j<(A+j+1)*S := by
  have f (i : ℕ) : ∃ k w : ℕ, (A+i)*3^w<2^k ∧ 2^k<(A+i+1)*3^w := by
    obtain ⟨k,_,w,_,u,v⟩ := CodexBCualquierCocienteEntero.dentro
      (by omega : 0<A+i) (by decide : 0<1) 0 0
    exact ⟨k,w,by simpa only [mul_one] using u,by simpa only [mul_one] using v⟩
  choose k w hw using f
  obtain ⟨W,g⟩ := denominador w n
  refine ⟨3^W,by positivity,fun j=>2^(k j)*3^(W-w j),fun j t=>⟨⟨_,_,rfl⟩,?_⟩⟩
  have h := g j t
  have r : 3^W=3^(w j)*3^(W-w j) := by rw [←pow_add,Nat.add_sub_of_le h]
  rw [r,←mul_assoc,←mul_assoc (A+j+1)]
  exact ⟨Nat.mul_lt_mul_of_pos_right (hw j).1 (by positivity),
    Nat.mul_lt_mul_of_pos_right (hw j).2 (by positivity)⟩

theorem prepara (p : 0<m) (n : ℕ) : ∃ A a, Preparadas n m A a := by
  let K := 2*n*n*(n+1)*m+3
  obtain ⟨S,l,b,u⟩ := serie (by unfold K;omega : 0<K) n
  let a : Escalas := fun j=>b j*m
  refine ⟨K*S,a,?_,?_,?_⟩
  · intro i j h v
    have t := (u i (by omega)).2.2
    have s := (u j v).2.1
    apply Nat.mul_lt_mul_of_pos_right _ p
    exact t.trans ((Nat.mul_le_mul_right S (by omega : K+i+1≤K+j)).trans_lt s)
  · have z : ∀ j≤n, K*S*m≤a j ∧ a j≤K*S*m+(n+1)*S*m := by
      intro j h
      have e := (u j h).2
      constructor
      · exact Nat.mul_le_mul_right m ((Nat.mul_le_mul_right S (by omega : K≤K+j)).trans e.1.le)
      · rw [←add_mul,←add_mul]
        exact Nat.mul_le_mul_right m (e.2.le.trans (Nat.mul_le_mul_right S (by omega)))
    have t := ancho n z
    rw [show K*S=2*(n*n*((n+1)*S*m))+3*S by unfold K;ring]
    omega
  · intro j h
    exact ⟨b j,(u j h).1, (Nat.mul_le_mul_right S (by omega : K≤K+j)).trans (u j h).2.1.le,rfl⟩

end CodexBAvocetasEscalas
#print axioms CodexBAvocetasEscalas.producto
#print axioms CodexBAvocetasEscalas.acota
#print axioms CodexBAvocetasEscalas.ancho
#print axioms CodexBAvocetasEscalas.denominador
#print axioms CodexBAvocetasEscalas.serie
#print axioms CodexBAvocetasEscalas.prepara
