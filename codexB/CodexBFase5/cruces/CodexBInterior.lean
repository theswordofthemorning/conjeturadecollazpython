import CodexBPerdida

/- Codex B · Toda franja fija de vecinos puede compartir la misma
   clase y dejar fuera al centro impar del nivel siguiente. -/
namespace CodexBInterior
open CodexBPerdida CodexBPliegue CodexBBalanceDoble CodexBClaseComun
open CodexBFronteraClase CodexBFronteraProgresion CodexBCopiaOrdenada
open IgualdadIdentitaria
open scoped Classical
noncomputable section
variable {P : ℕ → Prop} {m y n t R : ℕ}

def Franja (P : ℕ → Prop) (R n : ℕ) :=
  R<n ∧ ∀ z, z≤n+R → n≤z+R → P z

def Ruptura (P : ℕ → Prop) (R n : ℕ) :=
  Franja P R n ∧ ¬P (2*n+1)

def Comuna (R n : ℕ) := Franja (fun z=>Identicos z n) R n

theorem muestras (R : ℕ) :
    ∃ u r, 0<u ∧ ∀ i, Comuna R (u*i+r) := by
  obtain ⟨w,b,h⟩ := construye (by decide : 0<1) (2*R)
  obtain ⟨H,g⟩ := h w le_rfl 0 0
  obtain ⟨a,v⟩ := g H le_rfl
  refine ⟨2^H,a 1+R,by positivity,?_⟩
  intro i
  let z := 1+periodo 1 w*i
  have q : z%3≠0 := by
    have d : 3∣periodo 1 w*i :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : w≠0)) 1) i
    unfold z
    omega
  have e : a z=a 1+2^H*i := v.1 _ _
  have f (x : ℕ) (l : a z≤x) (k : x≤a z+2*R) : Identicos x z := by
    have h := identidad v q (show x-a z≤2*R by omega) (by decide : 0<1)
    rwa [zero_add,one_mul,Nat.add_sub_of_le l] at h
  have := (v.2 z q).1
  exact ⟨by omega,fun x l k=>identicos_trans (f x (by omega) (by omega))
    (identicos_symm (f _ (by omega) (by omega)))⟩

theorem exacta (c : ∀ x y, Identicos x y → (P x ↔ P y)) (h : Comuna R n) :
    punto (Franja P R) n = punto P n := by
  have t : Franja P R n ↔ P n := by
    refine ⟨fun e=>e.2 n (by omega) (by omega),fun e=>⟨h.1,?_⟩⟩
    exact fun x l k=>(c _ _ (h.2 x l k)).mpr e
  simp only [punto,t]

theorem localiza (p : ∀ i, P (2*i) ↔ P i)
    (h : Sale (Franja P (2*R+2)) n) :
    ∃ t, t≤n+(R+1) ∧ n≤t+(R+1) ∧ Ruptura P R t := by
  obtain ⟨⟨l,g⟩,b⟩ := h
  obtain ⟨e,k,a⟩ : ∃ e≤1, ¬Franja P (2*R+2) (2*n+e) := by
    rcases b with u|u
    · exact ⟨0,by decide,u⟩
    · exact ⟨1,le_rfl,u⟩
  unfold Franja at a
  have w := not_forall.mp (mt (And.intro (by omega : 2*R+2<2*n+e)) a)
  obtain ⟨z,s⟩ := w
  push Not at s
  obtain ⟨u,v,b⟩ := s
  rcases Nat.mod_two_eq_zero_or_one z with d|d
  · have f : P (z/2) := g _ (by omega) (by omega)
    exact False.elim (b (by simpa only [show 2*(z/2)=z by omega] using (p _).mpr f))
  · refine ⟨z/2,by omega,by omega,⟨by omega,fun x i j=>g x (by omega) (by omega)⟩,?_⟩
    rwa [show 2*(z/2)+1=z by omega]

theorem interior (p : ∀ i, P (2*i) ↔ P i)
    (c : ∀ x y, Identicos x y → (P x ↔ P y))
    (v : ∀ u r, 0<u → ¬Cambios (fun i=>punto P (u*i+r))) (R : ℕ) :
    ¬Raro (Ruptura P R) := by
  intro f
  obtain ⟨u,r,k,q⟩ := muestras (2*R+2)
  apply pierde (P:=Franja P (2*R+2)) k (v u r k) (Or.inl (fun i=>exacta c (q i)))
  exact proximidad f (R+1) (fun _ _ g=>localiza p g)

theorem respeta (m x y : ℕ) (h : Identicos x y) : Clase m x ↔ Clase m y :=
  ⟨fun t=>identicos_trans (identicos_symm h) t,fun t=>identicos_trans h t⟩

theorem duplica (m i : ℕ) : Clase m (2*i) ↔ Clase m i := by
  apply respeta
  refine ⟨1,0,?_⟩
  change paso (2*i)=i
  rw [paso_par (by omega)];omega

theorem ambos (a : 0<m) (b : 0<y) (h : ¬Identicos m y) (R : ℕ) :
    ¬Raro (Ruptura (Clase m) R) ∧ ¬Raro (Ruptura (fun z=>¬Clase m z) R) := by
  constructor
  · exact interior (duplica m) (respeta m) (fun u r k=>vecinos a b h k r) R
  apply interior (fun i=>not_congr (duplica m i)) (fun x y t=>not_congr (respeta m x y t)) _ R
  intro u r k s
  have eq : punto (fun z=>¬Clase m z)=(fun n=>1-marca m n) := by
    funext n
    by_cases z : Clase m n <;> simp [punto,marca,z]
  rw [eq] at s
  exact vecinos a b h k r (complemento (f:=fun n=>marca m (u*n+r)) s)

end
end CodexBInterior
#print axioms CodexBInterior.muestras
#print axioms CodexBInterior.localiza
#print axioms CodexBInterior.interior
#print axioms CodexBInterior.ambos
