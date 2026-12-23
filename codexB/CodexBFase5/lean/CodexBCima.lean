import CodexBVuelta

/- Codex B · Cada impar admisible ocupa una sola cima y viceversa.
   Una cima de T es el extremo par de una racha impar no vacía. -/
namespace CodexBCima
open Salidas CodexBPrimerExceso CodexBFila CodexBIdentidad IgualdadIdentitaria
variable {x y z s b d n : ℕ}

inductive Sube : ℕ → ℕ → Prop where
  | aqui (x : ℕ) : Sube x x
  | mas {x y : ℕ} (p : x%2=1) (r : Sube (T x) y) : Sube x y

def calcula : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => if x%2=1 then calcula k (T x) else x

def cima (x : ℕ) := calcula (x+1) x
def fila (x : ℕ) := cima x/2

theorem crece (p : x%2=1) : x<T x ∧ T x%3=2 := by
  unfold T;split <;> omega

theorem orden (r : Sube x y) : x≤y := by
  induction r with
  | aqui => exact le_rfl
  | mas p _ ih => exact (crece p).1.le.trans ih

theorem luego (r : Sube x y) (t : Sube y z) : Sube x z := by
  induction r with
  | aqui => exact t
  | mas p _ ih => exact .mas p (ih t)

theorem ultimo (r : Sube x y) : x=y ∨ ∃ t, Sube x t ∧ t%2=1 ∧ T t=y := by
  induction r with
  | aqui => exact Or.inl rfl
  | @mas a b p _ ih =>
    rcases ih with g|⟨t,h,l,e⟩
    · exact Or.inr ⟨a,.aqui _,p,g⟩
    exact Or.inr ⟨t,.mas p h,l,e⟩

theorem pie_unico (p : x%3≠2) (q : y%3≠2)
    (a : Sube x z) (r : Sube y z) : x=y := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    rcases ultimo a with g|⟨u,j,t,e⟩
    · subst z
      rcases ultimo r with h|⟨v,_,l,k⟩
      · exact h.symm
      have := (crece l).2
      omega
    have m := crece t
    rcases ultimo r with h|⟨v,s,l,k⟩
    · omega
    have eq : u=v := by unfold T at e k;split_ifs at * <;> omega
    subst v
    exact ih u (by omega) j s

theorem fin_unico (a : Sube x y) (r : Sube x z) (p : y%2=0) (q : z%2=0) :
    y=z := by
  induction a with
  | aqui =>
    cases r with
    | aqui => rfl
    | mas => omega
  | mas w _ ih =>
    cases r with
    | aqui => omega
    | mas _ s => exact ih s p

theorem termina (h : ¬2^d ∣ x+1) : Sube x (calcula d x) ∧ calcula d x%2=0 := by
  induction d generalizing x with
  | zero => simp at h
  | succ d ih =>
    rw [calcula]
    split
    · rename_i p
      have q : ¬2^d ∣ T x+1 := by
        intro g
        have k : 2^(d+1) ∣ 2*(T x+1) := by
          rw [pow_succ']
          exact Nat.mul_dvd_mul_left _ g
        rw [show 2*(T x+1)=3*(x+1) by unfold T;split <;> omega] at k
        exact h (((Nat.Coprime.pow_left (d+1) (by decide : Nat.Coprime 2 3))).dvd_of_dvd_mul_left k)
      obtain ⟨s,t⟩ := ih q
      exact ⟨.mas p s,t⟩
    exact ⟨.aqui _,by omega⟩

theorem correcta (x : ℕ) : Sube x (cima x) ∧ cima x%2=0 := by
  apply termina
  intro r
  exact (Nat.lt_pow_self (by decide : 1<2) (n:=x+1)).not_ge (Nat.le_of_dvd (by omega) r)

theorem es_cima (p : x%2=1) : x<cima x ∧ Fila (fila x) ∧ cima x=2*fila x := by
  obtain ⟨k,l⟩ := correcta x
  obtain r|⟨z,t,f,g⟩ := ultimo k
  · omega
  have a := orden t
  have b := crece f
  unfold fila Fila
  omega

theorem inyectiva (p : Admite x) (q : Admite y) (h : fila x=fila y) : x=y := by
  have k : cima x=cima y := by rw [(es_cima p.1).2.2,h,(es_cima q.1).2.2]
  exact pie_unico p.2 q.2 (correcta x).1 (by rw [k];exact (correcta y).1)

theorem pie (h : y%3=2) : ∃ x, Admite x ∧ Sube x y := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    let z := (2*y-1)/3
    have p : z%2=1 := by unfold z;omega
    have e : T z=y := by unfold z T;split <;> omega
    have l := (crece p).1
    have r : Sube z y := .mas p (by rw [e];exact .aqui _)
    by_cases q : z%3=2
    · obtain ⟨x,m,a⟩ := ih z (by omega) q
      exact ⟨x,m,luego a r⟩
    exact ⟨z,⟨p,q⟩,r⟩

theorem sobre (h : Fila n) : ∃! x, Admite x ∧ fila x=n := by
  obtain ⟨x,p,m⟩ := pie (by unfold Fila at h;omega : (2*n)%3=2)
  have a := fin_unico (correcta x).1 m (correcta x).2 (by omega)
  have g : fila x=n := by unfold fila;omega
  exact ⟨x,⟨p,g⟩,fun _ r=>inyectiva r.1 p (r.2.trans g.symm)⟩

theorem por_primera (a : Sube x y) (h : y=b+1) : Sale b x y := by
  induction a with
  | aqui => exact .fuera (by omega)
  | mas p r ih => exact .dentro (by have := (crece p).1;have := orden r;omega) (ih h)

theorem misma (p : Admite x) : Identicos x (fila x) := by
  have aux {u v} (a : Sube u v) : ∃ i, iterar i u=v := by
    induction a with
    | aqui => exact ⟨0,rfl⟩
    | mas _ _ ih => obtain ⟨i,e⟩ := ih;exact ⟨i+1,e⟩
  obtain ⟨i,f⟩ := aux (correcta x).1
  exact (shortcut _ _).mpr ⟨i+1,0,by rw [CodexBVisita.paso,f,(es_cima p.1).2.2];simp [iterar,T]⟩

end CodexBCima

#print axioms CodexBCima.correcta
#print axioms CodexBCima.es_cima
#print axioms CodexBCima.inyectiva
#print axioms CodexBCima.sobre
#print axioms CodexBCima.por_primera
#print axioms CodexBCima.misma
