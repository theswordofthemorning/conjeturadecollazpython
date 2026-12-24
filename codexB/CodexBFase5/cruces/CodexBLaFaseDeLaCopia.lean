import CodexBElInicioDeCadaCambio

/- Codex B · R380. Un bloque binario deja libre una cabecera, marca una fase y lleva un símbolo en su última posición. Cualquier empate de al menos un bloque conserva la fase. -/
namespace CodexBLaFaseDeLaCopia
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s c w z : ℕ → ℕ} {a b d h i j k L m n p q r t u v x y H N A B I J K : ℕ}
set_option maxHeartbeats 2250000

def copia (L : ℕ) (c s : ℕ → ℕ) (i : ℕ) :=
  if i%L=L-1 then s (i/L) else c (i%L)

structure Marca (L d : ℕ) (c : ℕ → ℕ) : Prop where
  largo : 2*d+4≤L
  separa : ∀ r, 0<r → 2*r≤L → c d≠c (d+r)

theorem alcanza (l : d<L) (i : ℕ) : ∃ t<L, (i+t)%L=d := by
  have b := Nat.mod_lt i (by omega : 0<L)
  by_cases u : i%L≤d
  · refine ⟨d-i%L,by omega,?_⟩
    rw [←Nat.mod_add_mod,Nat.add_sub_of_le u,Nat.mod_eq_of_lt l]
  refine ⟨L+d-i%L,by omega,?_⟩
  rw [←Nat.mod_add_mod,Nat.add_sub_of_le (by omega : i%L≤L+d),
    Nat.mod_eq_sub_mod (by omega : L+d≥L),Nat.add_sub_cancel_left,Nat.mod_eq_of_lt l]

theorem impide (g : Marca L d c) (v : L≤K) (p : 0<r) (b : 2*r≤L)
    (q : j ≡ i+r [MOD L]) (e : Igual (copia L c s) i j K) : False := by
  have w := g.largo
  obtain ⟨t,u,y⟩ := alcanza (by omega : d<L) i
  have z : (j+t)%L=d+r := by
    have f := q.add_right t
    rw [add_right_comm] at f
    unfold Nat.ModEq at f
    rw [f,←Nat.mod_add_mod,y,Nat.mod_eq_of_lt (by omega : d+r<L)]
  have k := e t (u.trans_le v)
  rw [copia,copia,y,z,ite_eq_right (by omega : d≠L-1),
    ite_eq_right (by omega : d+r≠L-1)] at k
  exact g.separa _ p b k

theorem mismo (g : Marca L d c) (v : L≤K) (e : Igual (copia L c s) i j K)
    (l : i%L<j%L) : False := by
  have w := g.largo
  have a := Nat.mod_lt i (by omega : 0<L)
  have b := Nat.mod_lt j (by omega : 0<L)
  by_cases o : 2*(j%L-i%L)≤L
  · apply impide g v (by omega) o _ e
    unfold Nat.ModEq
    rw [←Nat.mod_add_mod,Nat.add_sub_of_le l.le,Nat.mod_eq_of_lt b]
  apply impide g v (r:=L+i%L-j%L) (by omega) (by omega) _
    (CodexBPrimerasPosicionesDeUnTexto.simetrica e)
  unfold Nat.ModEq
  rw [←Nat.mod_add_mod,Nat.add_sub_of_le (by omega : j%L≤L+i%L),
    Nat.mod_eq_sub_mod (by omega : L+i%L≥L),Nat.add_sub_cancel_left,Nat.mod_eq_of_lt a]

theorem fase (g : Marca L d c) (v : L≤K) (e : Igual (copia L c s) i j K) :
    i%L=j%L :=
  le_antisymm (le_of_not_gt (mismo g v (CodexBPrimerasPosicionesDeUnTexto.simetrica e)))
    (le_of_not_gt (mismo g v e))

end CodexBLaFaseDeLaCopia
#print axioms CodexBLaFaseDeLaCopia.alcanza
#print axioms CodexBLaFaseDeLaCopia.impide
#print axioms CodexBLaFaseDeLaCopia.mismo
#print axioms CodexBLaFaseDeLaCopia.fase
