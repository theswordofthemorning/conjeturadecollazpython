import CodexBBalanceDoble

/- Codex B · Si hay dos clases, un mismo color fijo aparece a ambos
   lados de un impar de otro color y también en el caso recíproco.
   Las dos afirmaciones tienen coste armónico infinito por separado. -/
namespace CodexBAislados
open Auditoria CodexBPliegue CodexBTresRestos CodexBBalanceDoble
open CodexBFronteraClase IgualdadIdentitaria
noncomputable section
variable {f : ℕ → ℝ} {m y : ℕ}

def Binaria (f : ℕ → ℝ) := ∀ n, f n=0 ∨ f n=1
def Fuera (f : ℕ → ℝ) (n : ℕ) := f n=1 ∧ f (2*n+1)=0 ∧ f (n+1)=1
def Dentro (f : ℕ → ℝ) (n : ℕ) := f n=0 ∧ f (2*n+1)=1 ∧ f (n+1)=0
def Mixto (f : ℕ → ℝ) (n : ℕ) := f n≠f (n+1) ∧ f (2*n+1)=1
def Sube (f : ℕ → ℝ) (n : ℕ) := f n=0 ∧ f (2*n+1)=1
def Baja (f : ℕ → ℝ) (n : ℕ) := f n=1 ∧ f (2*n+1)=0

theorem ocho (p : Par f) (s : Impar f) (n : ℕ) : f (8*n+5)=f (4*n+2) := by
  rw [show 8*n+5=2*(4*n+2)+1 by omega,←s,show 3*(4*n+2)+2=2*(2*(3*n+2)) by omega,
    p,p,s,show 4*n+2=2*(2*n+1) by omega,p]

theorem dos_unos (c : Binaria f) (p : Par f) (h : Raro (Fuera f)) : Raro (Mixto f) := by
  let g := fun n => f n*f (n+1)
  rw [forma]
  refine compensa (p:=g) ?_ ?_ ?_ (valor _) (fun n=>mul_nonneg (by norm_num) (valor _ n)) h.doble
  · intro n
    rcases c n with l|l <;> rcases c (n+1) with r|r <;> norm_num [g,l,r]
  · intro n
    rcases c n with l|l <;> rcases c (n+1) with r|r <;> norm_num [g,l,r]
  · intro n
    unfold g
    rw [show 2*n+1+1=2*(n+1) by omega,p,p]
    rcases c n with l|l <;> rcases c (n+1) with r|r <;> rcases c (2*n+1) with t|t <;>
      norm_num [punto,Mixto,Fuera,l,r,t]

theorem cerca (c : Binaria f) (p : Par f) (s : Impar f) (h : Raro (Mixto f)) :
    Raro (Sube f) := by
  apply (h.union ((h.restringe (by decide : 0<2) 1).union
    (h.restringe (by decide : 0<4) 2))).menor
  rintro n ⟨a,b⟩
  rcases c (n+1) with r|r
  · have e : f (2*n+1+1)=0 := by rw [show 2*n+1+1=2*(n+1) by omega,p,r]
    have t : f (4*n+2)=1 := by rw [show 4*n+2=2*(2*n+1) by omega,p,b]
    right
    rcases c (2*(2*n+1)+1) with k|k
    · right
      refine ⟨?_,?_⟩
      · rw [show 4*n+2+1=2*(2*n+1)+1 by omega,k,t];norm_num
      · rw [show 2*(4*n+2)+1=8*n+5 by omega,ocho p s,t]
    · exact Or.inl ⟨by rw [b,e];norm_num,k⟩
  · exact Or.inl ⟨by rw [a,r];norm_num,b⟩

theorem equilibrio (c : Binaria f) (p : Par f) (h : Raro (Sube f)) :
    Raro (Baja f) := by
  rw [forma]
  refine compensa (p:=fun n=>1-f n) ?_ ?_ ?_ (valor _) (valor _) (forma.mp h)
  · intro n;rcases c n with e|e <;> norm_num [e]
  · intro n;rcases c n with e|e <;> norm_num [e]
  · intro n
    rw [p]
    rcases c n with l|l <;> rcases c (2*n+1) with t|t <;> norm_num [punto,Sube,Baja,l,t]

theorem copia (c : Binaria f) (p : Par f) (h : Raro (Sube f)) : Arbol f := by
  apply Casi.reunir (m:=2) (by decide)
  intro j t
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · exact Casi.exacta (fun n => by rw [show (2*n+0)/2=n by omega,add_zero,p])
  have a := h.union (equilibrio c p h)
  unfold Casi
  apply Summable.congr (forma.mp a)
  intro n
  dsimp only
  rw [show (2*n+1)/2=n by omega]
  rcases c n with l|l <;> rcases c (2*n+1) with u|u <;> norm_num [punto,Sube,Baja,l,u]

theorem aislamiento (c : Binaria f) (p : Par f) (s : Impar f) (h : ¬ Arbol f) :
    ¬ Raro (Fuera f) := fun e=>h (copia c p (cerca c p s (dos_unos c p e)))

theorem inverso (c : Binaria f) (p : Par f) (s : Impar f) (h : ¬Arbol f) :
    ¬Raro (Dentro f) := by
  let g := fun n=>1-f n
  have b : Binaria g := by intro n;rcases c n with e|e <;> simp [g,e]
  have t : ¬Arbol g := by
    intro a
    apply h
    unfold CodexBPliegue.Arbol Casi at a ⊢
    apply Summable.congr a
    intro n
    unfold g
    rw [show 1-f n-(1-f (n/2))= -(f n-f (n/2)) by ring,abs_neg]
  intro a
  apply aislamiento b (fun n=>by unfold g;rw [p]) (fun n=>by unfold g;rw [s]) t
  apply a.menor
  rintro n ⟨i,j,k⟩
  unfold g at i j k
  exact ⟨by linarith,by linarith,by linarith⟩

theorem color (m : ℕ) : Binaria (marca m) := by
  intro n
  unfold marca
  split <;> simp

theorem ambos (a : 0<m) (b : 0<y) (d : ¬Identicos m y) :
    ¬Raro (Fuera (marca m)) ∧ ¬Raro (Dentro (marca m)) := by
  have h := continua a b d (by decide : 0<1) 0
  simp only [one_mul,add_zero] at h
  exact ⟨aislamiento (color m) (par m) (impar m) h,inverso (color m) (par m) (impar m) h⟩

end
end CodexBAislados
#print axioms CodexBAislados.ocho
#print axioms CodexBAislados.dos_unos
#print axioms CodexBAislados.cerca
#print axioms CodexBAislados.aislamiento
#print axioms CodexBAislados.ambos
