import CodexBInversasRectas

/- Codex B · La profundidad y el peso de una llegada bajo b+1
   están acotados por b. Las copias sólo necesitan el peso real. -/
namespace CodexBPesoArbol
open Salidas Reinicios CodexBArbolCima CodexBTraslado Finset
variable {b i j k l x u W K : ℕ}

def Acota (b W : ℕ) := ∀ {x i}, Llega b i x → peso i x≤W

theorem cola (e : Llega b (j+k) x) : Llega b k (iterar j x) :=
  ⟨by rw [←sumar,e.1],fun _ h=>by rw [←sumar];exact e.2 _ (by omega)⟩

theorem una (e : Llega b i x) (r : Llega b j x) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · have := r.2 i h;rw [e.1] at this;omega
  · exact h
  have := e.2 j h;rw [r.1] at this;omega

theorem profundidad (e : Llega b i x) : i≤b := by
  have p {j : ℕ} (h : j< i) : Llega b (i-j) (iterar j x) :=
    cola (by rwa [Nat.add_sub_of_le h.le])
  have u := card_le_card_of_injOn (s:=range i) (t:=Icc 1 b) (fun j=>iterar j x)
    (fun j hj=>mem_Icc.mpr ⟨pos (fin (p (mem_range.mp hj))),e.2 j (mem_range.mp hj)⟩)
    (by
      intro j a k c r
      change iterar j x=iterar k x at r
      have f := mem_range.mp a
      have g := mem_range.mp c
      have s := p f
      rw [r] at s
      have := una s (p g)
      omega)
  simpa using u

theorem universal (b : ℕ) : Acota b b :=
  fun e=>(Cota.tope _ _).trans (profundidad e)

theorem avance (l : peso i x≤K) (t : ℕ) :
    iterar i (x+paso K i x*t)=iterar i x+3^K*t ∧
    peso i (x+paso K i x*t)=peso i x := by
  unfold CodexBTraslado.paso
  rw [mul_assoc]
  have r := alzar i x (3^(K-peso i x)*t)
  rwa [←mul_assoc (3^peso i x),←pow_add,Nat.add_sub_of_le l] at r

theorem un_paso (l : peso (i+1) x≤K) (t : ℕ) :
    T (x+paso K (i+1) x*t)=T x+paso K i (T x)*t := by
  have q := (alzar 1 x (2^i*3^(K-peso (i+1) x)*t)).1
  have w : peso 1 x=x%2 := by simp [peso]
  have h : x%2+(K-peso (i+1) x)=K-peso i (T x) := by
    rw [peso] at l ⊢
    omega
  change T (x+2^1*_)=T x+3^peso 1 x*_ at q
  rw [w,←mul_assoc (3^_),mul_left_comm _ (2^i),←pow_add,h] at q
  unfold CodexBTraslado.paso
  rw [pow_succ',mul_assoc,mul_assoc]
  simpa only [pow_one,mul_assoc] using q

end CodexBPesoArbol

#print axioms CodexBPesoArbol.profundidad
#print axioms CodexBPesoArbol.universal
#print axioms CodexBPesoArbol.avance
#print axioms CodexBPesoArbol.un_paso
