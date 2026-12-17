/- Un mismo conjunto indexado de enteros, fechas y precios óptimos. -/
import FamiliaBanda
namespace TodoBanda
set_option exponentiation.threshold 10000
open Salidas MinimosTecho PalabrasExcursion BinomialesCaida PresupuestoDoble
open BandaMinimos PrecioMinimo
variable {X M m h n j : Nat}

def Resultado (X M m n j : Nat) :=
  1<m ∧ m≤X ∧ M<24*n+17 ∧ 24*n+17<16*M ∧ Primero (24*n+17) m ∧
  j^10000<X^2101 ∧ DosParesFinales.Primera m j ∧
  (∃ i, i<j ∧ 2*M<iterar i m) ∧ ∀ i, i≤j → iterar i m<72*M

theorem pasar (g : 4194304≤h) (p : 2^h≤X) (u : Banda M X (2^(plazo h+1)) m) :
    ∃ n j, Resultado X M m n j := by
  obtain ⟨a,b,⟨n,c,d,t⟩,j,w,f,r,l⟩ := u
  have z := Nat.pow_lt_pow_left w (by decide : 10000≠0)
  exact ⟨n,j,a.1,b,c,d,t,Nat.lt_of_lt_of_le z (TodoDoble.tiempo g p),f,r,l⟩

theorem mismoPrecio {m' j' : Nat} (v : X^28<(M+1)^25)
    (g : 2^h≤X) (u : Resultado X M m n j) (w : Resultado X M m' n j') : m=m' := by
  have a := (OctavaDoble.inferior g v).1
  have b := u.2.2.1
  have c := u.2.1
  have d := w.2.1
  exact distinto u.2.2.2.2.1 w.2.2.2.2.1 (by omega) (by omega)

set_option exponentiation.threshold 4194304 in
theorem todo (g : 2^4194304≤X) :
    ∃ M B, M^25≤X^28 ∧ X^28<(M+1)^25 ∧ X^8539<B^10000 ∧
      ∃ m n j : Nat → Nat, (∀ i, i<B → Resultado X M (m i) (n i) (j i)) ∧
        (∀ a b, a<B → b<B → m a=m b → a=b) ∧
        (∀ a b, a<B → b<B → n a=n b → a=b) := by
  have s : X≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) g)
  have a : 4194304≤X.log2 := (Nat.le_log2 s).mpr g
  have p := Nat.log2_self_le s
  have u := Nat.lt_log2_self (n:=X)
  obtain ⟨M,t,v⟩ := OctavaDoble.techo X
  obtain ⟨m,y,d⟩ := FamiliaBanda.octava a p u t v
  let B := 2^(exponente X.log2+1)
  have z (i : Nat) : ∃ n j, i<B → Resultado X M (m i) n j := by
    by_cases e : i<B
    · obtain ⟨n,j,r⟩ := pasar a p (y i e)
      exact ⟨n,j,fun _ => r⟩
    exact ⟨0,0,fun l => False.elim (e l)⟩
  let n (i : Nat) := Classical.choose (z i)
  let j (i : Nat) := Classical.choose (Classical.choose_spec (z i))
  have b (i : Nat) : i<B → Resultado X M (m i) (n i) (j i) :=
    Classical.choose_spec (Classical.choose_spec (z i))
  refine ⟨M,B,t,v,TodoDoble.cantidad u,m,n,j,b,d,?_⟩
  intro i k e f h
  have w := b i e
  rw [h] at w
  exact d i k e f (mismoPrecio v p w (b k f))

end TodoBanda
#print axioms TodoBanda.pasar
#print axioms TodoBanda.mismoPrecio
#print axioms TodoBanda.todo
