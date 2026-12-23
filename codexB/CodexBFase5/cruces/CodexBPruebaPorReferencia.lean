import CodexBDosRepresentantes

/- Codex B · Certificado con fechas acotadas. Sólo se compara
   cada origen con una referencia. Se elige el último índice de
   incorporación observado y se conservan TODOS los destinos comunes,
   incluso los alcanzados después del plazo. -/
namespace CodexBPruebaPorReferencia
open CodexBDosRepresentantes Function
open scoped Classical
universe u
variable {X : Type u} {f : X → X} {S : X → Prop} {a b c v w : X} {d i j k D : ℕ}

def Toca (f : X → X) (a b : X) (d D : ℕ) :=
  ∃ i≤d, ∃ j≤D, f^[i] a=f^[j] b

def Cubre (f : X → X) (S : X → Prop) (a : X) (d D : ℕ) :=
  ∀ x, S x → Toca f a x d D

theorem mono (g : Toca f a b i j) (p : i≤d) (q : j≤D) : Toca f a b d D := by
  obtain ⟨k,u,l,v,t⟩ := g
  exact ⟨k,Nat.le_trans u p,l,Nat.le_trans v q,t⟩

theorem termina (g : Toca f a b d D) :
    ∃ k≤D+d, f^[k] b=f^[d] a := by
  obtain ⟨i,l,j,r,t⟩ := g
  refine ⟨d-i+j,by omega,?_⟩
  rw [iterate_add_apply,←t,←iterate_add_apply,Nat.sub_add_cancel l]

theorem ultimo (ha : S a) (g : Cubre f S a d D)
    (p : ∀ i<d, ¬Cubre f S a i D) :
    ∃ b, S b ∧ ∃ j≤D, f^[d] a=f^[j] b ∧
       ∀ i<d, ∀ k≤D, f^[i] a≠f^[k] b := by
  by_cases t : d=0
  · exact ⟨a,ha,0,Nat.zero_le _,by rw [t],fun i v=>(Nat.not_lt_zero i (t ▸ v)).elim⟩
  have r : ∃ b, S b ∧ ¬Toca f a b (d-1) D := by
    apply Classical.byContradiction
    exact fun h=>p _ (Nat.sub_lt (Nat.pos_of_ne_zero t) (by decide : 0<1))
      (fun x l=>Classical.byContradiction fun e=>h ⟨x,l,e⟩)
  obtain ⟨b,l,h⟩ := r
  obtain ⟨i,u,j,v,w⟩ := g _ l
  have q : i=d := Nat.le_antisymm u (Nat.le_of_not_lt fun e=>h ⟨i,Nat.le_sub_one_of_lt e,j,v,w⟩)
  exact ⟨b,l,j,v,q ▸ w,fun x a y k e=>h ⟨x,Nat.le_sub_one_of_lt a,y,k,e⟩⟩

theorem sin_limite (h : f^[d] a=f^[j] b) (l : j≤D)
    (p : ∀ i<d, ∀ k≤D, f^[i] a≠f^[k] b) : Junta f a b (f^[d] a) := by
  intro t
  refine ⟨fun u=>⟨Llega.trans ⟨_,rfl⟩ u,Llega.trans ⟨_,h.symm⟩ u⟩,?_⟩
  rintro ⟨⟨i,rfl⟩,⟨k,e⟩⟩
  by_cases v : d ≤ i
  · exact avanza _ _ v
  have r : j≤k := by
    by_contra g
    exact p i (Nat.lt_of_not_ge v) k (Nat.le_trans (Nat.le_of_not_ge g) l) e.symm
  rw [h,←e]
  exact avanza _ _ r

theorem certificado (ha : S a) (g : Cubre f S a k D) :
    ∃ d≤k, (∀ x, S x → ∃ i≤D+d, f^[i] x=f^[d] a) ∧
      Resume f S (f^[d] a) ∧
      ∃ b, S b ∧ Pareja f S a b ∧ Junta f a b (f^[d] a) ∧
        ∃ j≤D, f^[d] a=f^[j] b ∧ ∀ i<d, ∀ r≤D, f^[i] a≠f^[r] b := by
  have r : ∃ d, Cubre f S a d D := ⟨_,g⟩
  let d := Nat.find r
  have h : Cubre f S a d D := Nat.find_spec r
  obtain ⟨b,t,j,l,e,u⟩ := ultimo ha h (fun _ q=>Nat.find_min r q)
  have p := sin_limite e l u
  have y : Comun f S (f^[d] a) := by
    intro x g
    obtain ⟨i,_,c⟩ := termina (h x g)
    exact ⟨i,c⟩
  have s : Pareja f S a b :=
    fun w=>⟨fun r=>⟨r a ha,r b t⟩,fun c=>y.sigue ((p w).mpr c)⟩
  exact ⟨d,Nat.find_min' r g,fun x l=>termina (h x l),fun w=>(p w).trans (s w).symm,
    b,t,s,p,j,l,e,u⟩

end CodexBPruebaPorReferencia
#print axioms CodexBPruebaPorReferencia.termina
#print axioms CodexBPruebaPorReferencia.ultimo
#print axioms CodexBPruebaPorReferencia.sin_limite
#print axioms CodexBPruebaPorReferencia.certificado
