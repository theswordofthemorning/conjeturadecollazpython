import CodexBUnionDeV

/- Codex B · Unir por parejas no depende del orden. Para dar un
   nombre único incluso en un ciclo se elige la menor V que conserva
   exactamente los mismos destinos comunes. -/
namespace CodexBOrdenDeUnion
open CodexBUnionDeV CodexBPrimeraV CodexBVertice IgualdadIdentitaria
open CodexBOchoPasos CodexBParejaDeCadaV
open scoped Classical
variable {x y z v w a b c d i j : ℕ} {S R : List ℕ}

def Elegida (x y v : ℕ) := Junta x y v ∧ ∀ t, Junta x y t → v≤t

theorem elige (g : CodexBVertice.EsV x) (h : EsV y) (t : Identicos x y) :
    ∃ v, Elegida x y v := by
  have e := existe g h t
  exact ⟨Nat.find e,Nat.find_spec e,fun _ s=>Nat.find_min' e s⟩

theorem equivalentes (h : Grupo S v) (t : Grupo S w) : Va v w ∧ Va w v :=
  ⟨(h.2 w).mpr ((t.2 w).mp (aqui w)),(t.2 v).mpr ((h.2 v).mp (aqui v))⟩

theorem ciclo (q : v≠w) (h : Va v w) (t : Va w v) :
    ∃ i, camino (i+1) v=v := by
  obtain ⟨i,f⟩ := h
  obtain ⟨j,g⟩ := t
  cases i with
  | zero => exact (q f).elim
  | succ i => exact ⟨i+j,by rw [show i+j+1=i+1+j by omega,camino_suma,f,g]⟩

theorem unica (h : Elegida x y v) (g : Elegida a b w)
    (e : ∀ t, (Va x t ∧ Va y t) ↔ (Va a t ∧ Va b t)) : v=w :=
  le_antisymm (h.2 w ⟨g.1.1,fun t=>(g.1.2 t).trans (e t).symm⟩)
    (g.2 v ⟨h.1.1,fun t=>(h.1.2 t).trans (e t)⟩)

theorem conmuta (h : Elegida x y v) : Elegida y x v := by
  refine ⟨⟨h.1.1,fun t=>(h.1.2 t).trans and_comm⟩,fun t g=>?_⟩
  exact h.2 t ⟨g.1,fun s=>(g.2 s).trans and_comm⟩

theorem asocia (r : Junta x y a) (s : Junta y z b)
    (p : Elegida a z v) (q : Elegida x b w) : v=w := by
  apply unica p q
  intro t
  rw [r.2,s.2,and_assoc]

theorem reagrupa (r : Junta x y a) (g : Junta a z v) (h : EsV z) (p : EsV y) :
    ∃ b w, Elegida y z b ∧ Elegida x b w ∧ Va v w ∧ Va w v := by
  have f := identicos_trans (identidad r.ambos.2) g.iguales
  obtain ⟨b,t⟩ := elige p h f
  have e : ∃ w, Junta x b w := by
    refine ⟨v,g.1,fun j=>?_⟩
    rw [g.2,r.2,t.1.2,and_assoc]
  let w := Nat.find e
  have l : Elegida x b w := ⟨Nat.find_spec e,fun _ i=>Nat.find_min' e i⟩
  have c (j : ℕ) : Va v j ↔ Va w j := by rw [g.2,r.2,l.1.2,t.1.2,and_assoc]
  exact ⟨b,w,t,l,(c w).mpr (aqui _),(c v).mp (aqui _)⟩

theorem permuta (h : Grupo S v) (e : S.Perm R) : Grupo R v := by
  refine ⟨h.1,fun t=>?_⟩
  rw [h.2]
  exact forall_congr' fun n=>by rw [e.mem_iff]

theorem cuatro (q : ℕ) :
    let x := 512*q+196
    Grupo [x,x+1,x+8,x+9] (centro q) := by
  let x := 512*q+196
  obtain ⟨l,r,t,a,b,g,_,_⟩ := CodexBParejaDeCadaV.cuatro q
  have h := CodexBUnionDeV.primera (by unfold EsV A;omega) l r t
  have u := CodexBUnionDeV.primera (by unfold EsV B;omega) a b g
  exact une h.par u.par (dosV q)

end CodexBOrdenDeUnion
#print axioms CodexBOrdenDeUnion.elige
#print axioms CodexBOrdenDeUnion.equivalentes
#print axioms CodexBOrdenDeUnion.ciclo
#print axioms CodexBOrdenDeUnion.asocia
#print axioms CodexBOrdenDeUnion.reagrupa
#print axioms CodexBOrdenDeUnion.permuta
#print axioms CodexBOrdenDeUnion.cuatro
