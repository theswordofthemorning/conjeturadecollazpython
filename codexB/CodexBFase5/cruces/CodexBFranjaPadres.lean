import CodexBInterior

/- Codex B · Las pérdidas de una franja también existen en cualquier
   selección de columnas. El origen se sigue por su parámetro. -/
namespace CodexBFranjaPadres
open CodexBInterior CodexBPerdida CodexBFronteraProgresion CodexBBalanceDoble
open CodexBFronteraClase CodexBCopiaOrdenada CodexBClaseComun
open IgualdadIdentitaria
open scoped Classical
noncomputable section
variable {m y M R r u n : ℕ} {P S : ℕ → Prop} {σ : Prop}

def Cambio (P : ℕ → Prop) (R n : ℕ) :=
  Franja P R n ∧ ∃ e<2, ¬P (2*n+e)

def Grupo (m : ℕ) (σ : Prop) (x : ℕ) := (Clase m x ↔ σ)
def Fila (M : ℕ) (S P : ℕ → Prop) (t : ℕ) := ∀ r, S r → P (r+M*t)

theorem signo {x z : ℕ} (h : Identicos x z) : Grupo m σ x ↔ Grupo m σ z := by
  unfold Grupo
  rw [respeta m x z h]

theorem hijo (h : Sale (Franja P (2*R+2)) n) :
    ∃ t, t≤n+(R+1) ∧ n≤t+(R+1) ∧ Cambio P R t := by
  obtain ⟨⟨l,g⟩,b⟩ := h
  obtain ⟨e,k,a⟩ : ∃ e≤1, ¬Franja P (2*R+2) (2*n+e) := by
    rcases b with v|v
    · exact ⟨0,by decide,v⟩
    · exact ⟨1,le_rfl,v⟩
  unfold Franja at a
  obtain ⟨z,s⟩ := not_forall.mp (mt (And.intro (by omega : 2*R+2<2*n+e)) a)
  push Not at s
  obtain ⟨u,v,b⟩ := s
  refine ⟨z/2,by omega,by omega,⟨by omega,fun x i j=>g x (by omega) (by omega)⟩,z%2,by omega,?_⟩
  rwa [show 2*(z/2)+z%2=z by omega]

def Lee (P : ℕ → Prop) (M m : ℕ) (σ : Prop) :=
  ∀ t z, (∀ r<M, Identicos (r+M*t) z) → (P t ↔ Grupo m σ z)

theorem completa (a : ∃ x, S x) (b : ∀ x, S x → x<M) :
    Lee (Fila M S (Grupo m σ)) M m σ := by
  intro t z h
  obtain ⟨x,v⟩ := a
  exact ⟨fun q=>(signo (h x (b x v))).mp (q x v),
    fun q i l=>(signo (h i (b i l))).mpr q⟩

theorem observa (k : 0<M) (h : Lee P M m σ) (R : ℕ) :
    ∃ u r v, 0<u ∧ 0<v ∧ ∀ j, Franja P R (u*j+r) ↔ Grupo m σ (v*j+1) := by
  obtain ⟨w,s,f⟩ := construye k (2*R)
  obtain ⟨H,g⟩ := f w le_rfl 0 0
  obtain ⟨a,c⟩ := g H le_rfl
  refine ⟨2^H,a 1+R,periodo M w,by positivity,by unfold periodo;positivity,?_⟩
  intro j
  let z := periodo M w*j+1
  have q : z%3≠0 := by
    have d : 3∣periodo M w*j :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : w≠0)) M) j
    unfold z
    omega
  have e : a z=a 1+2^H*j := by unfold z;rw [add_comm];exact c.1 _ _
  have l := (c.2 z q).1
  have u (t : ℕ) (b : a z≤t) (d : t≤a z+2*R) : P t ↔ Grupo m σ z := by
    apply h
    intro r i
    have w' := identidad c q (show t-a z≤2*R by omega) i
    rwa [Nat.add_sub_of_le b] at w'
  constructor
  · intro y
    exact (u (a z) le_rfl (by omega)).mp (y.2 _ (by omega) (by omega))
  · intro y
    exact ⟨by omega,fun x l v=>(u x (by omega) (by omega)).mpr y⟩

theorem altera (a : 0<m) (b : 0<y) (h : ¬Identicos m y) (k : 0<M)
    (s : Lee P M m σ) (R : ℕ) : ¬Raro (Cambio P R) := by
  intro t
  obtain ⟨u,r,v,d,e,p⟩ := observa k s (2*R+2)
  have he := muestra (proximidad t (R+1) (Q:=Sale (Franja P (2*R+2)))
    (fun _ _ q=>hijo q)) d r
  have i : (fun j=>punto (Franja P (2*R+2)) (u*j+r)) =
      (fun j=>punto (Grupo m σ) (v*j+1)) := by
    funext j
    rw [punto,punto,p j]
  rw [i] at he
  apply vecinos a b h e 1
  by_cases z : σ
  · simpa only [punto,Grupo,z,iff_true,marca] using he
  have w : punto (Grupo m σ)=(fun n=>1-marca m n) := by
    funext n
    by_cases u : Clase m n <;> simp [punto,Grupo,z,marca,u]
  rw [w] at he
  exact complemento (f:=fun n=>marca m (v*n+1)) he

theorem seleccion (a : 0<m) (b : 0<y) (h : ¬Identicos m y) (k : 0<M)
    (l : ∃ x, S x) (v : ∀ x, S x → x<M) (R : ℕ) (σ : Prop) :
    ¬Raro (Cambio (Fila M S (Grupo m σ)) R) :=
  altera a b h k (completa l v) R

theorem una (a : 0<m) (b : 0<y) (h : ¬Identicos m y) (l : r<M)
    (R : ℕ) (σ : Prop) :
    ¬Raro (Cambio (fun n=>Grupo m σ (r+M*n)) R) :=
  altera a b h (by omega : 0<M) (m:=m) (σ:=σ) (fun _ _ g=>signo (g r l)) R

end
end CodexBFranjaPadres
#print axioms CodexBFranjaPadres.hijo
#print axioms CodexBFranjaPadres.observa
#print axioms CodexBFranjaPadres.altera
#print axioms CodexBFranjaPadres.seleccion
#print axioms CodexBFranjaPadres.una
