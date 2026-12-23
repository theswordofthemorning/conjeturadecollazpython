import CodexBMinimoPrecio

/- Codex B · No hace falta alcanzar el segundo árbol si ya apareció
   una caída estricta por debajo de la entrada mínima de la izquierda. -/
namespace CodexBParadaPrecio
open Salidas Reinicios CodexBTraslado CodexBLecturaCima CodexBCimaBaja
open CodexBUmbralArbol CodexBPrimerRecord CodexBCimaSube CodexBImparesDistintos
variable {b x i k n : ℕ}

def Cae (b i x k : ℕ) := 3^peso k (b+1)*3^peso i x < 2^k*2^i
def Hasta (b k : ℕ) := ∀ j<k, 3^peso j (b+1)≤2^j

theorem anticipa (a : Izquierda b i x) (h : Hasta b k) (q : Cae b i x k) :
    Lee b x := by
  let K := b+1
  let M := larga (b+1) k
  have e : 0<M := by unfold M larga;positivity
  have u : peso i x≤K :=
    ((CodexBPesoArbol.universal b) (original a.1.1)).trans (Nat.le_succ b)
  have m : 3^K*3^peso k (b+1) < paso K i x*2^k := calc
    _ = (3^peso k (b+1)*3^peso i x)*3^(K-peso i x) := by
      rw [mul_assoc,←pow_add 3 (peso i x),Nat.add_sub_of_le u,mul_comm]
    _ < (2^k*2^i)*3^(K-peso i x) := Nat.mul_lt_mul_of_pos_right q (by positivity)
    _ = _ := by unfold CodexBTraslado.paso;ring
  refine ⟨3^K*2^k*M,paso K i x*2^k*M,by positivity,?_⟩
  intro t p
  rw [mul_assoc,mul_assoc,mul_assoc,mul_assoc]
  exact CodexBCimaBaja.pierde a (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right M p) m h

def rastrea (l r : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0,_,_,_,_ => none
  | n+1,k,y,A,B =>
    if B<A then some (k,y-1)
    else if A*r<B*l then none
    else rastrea l r n (k+1) (T y) (A*3^(y%2)) (B*2)

def largo (b : ℕ) := 2*(b+1)*(b+1)+1

def salta (b i x : ℕ) := rastrea (2^i) (3^peso i x) (largo b) 0 (b+1) 1 1

def Salida (b x : ℕ) : Option (ℕ × ℕ) → Prop
  | none => Lee b x
  | some (j,c) => Siguiente b j c

theorem correcta (a : Izquierda b i x) (h : Hasta b k) (r : k+n=largo b) :
    Salida b x (rastrea (2^i) (3^peso i x) n k (iterar k (b+1)) (3^peso k (b+1)) (2^k)) := by
  induction n generalizing k with
  | zero =>
    apply sin_record a
    have q : 1*(b+1)≤(b+1)^5 := by rw [one_mul];exact Nat.le_self_pow (by decide) _
    have t := (no_hay (by omega : 0<b+1) (by decide : 0<1) q (by
      intro j l
      rw [one_mul] at l
      unfold largo at r
      simpa using h j (by omega))).1
    simpa using t
  | succ n ih =>
    rw [rastrea]
    split
    · rename_i z
      have f := BasesPadres.positivo k (b+1) (by omega)
      exact ⟨⟨by simpa using z,fun j l=>by simpa using h j l⟩,by omega⟩
    rename_i l
    split
    · rename_i z
      exact anticipa a h z
    have g : Hasta b (k+1) := by
      intro j t
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with rfl|d
      · exact le_of_not_gt l
      exact h j d
    have v := ih g (by omega)
    rw [CodexBVisita.paso,peso_uno,pow_add,pow_succ 2 k] at v
    exact v

theorem valido (a : Izquierda b i x) : Salida b x (salta b i x) :=
  correcta (k:=0) a (by intro j l;omega) (by simp)

end CodexBParadaPrecio

#print axioms CodexBParadaPrecio.anticipa
#print axioms CodexBParadaPrecio.valido
