import CodexBCadaBloqueLeeUnaLetra

/- Codex B · R382. El primer empate se amplía en las dos posiciones por L y cada ancho ocupa L anchos seguidos. Vale también cuando no se ve ningún empate. -/
namespace CodexBAmpliarTodasLasPrimerasParejas
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBLaFaseDeLaCopia (copia Marca fase)
open CodexBCadaBloqueLeeUnaLetra (baja sube divide)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s c w z : ℕ → ℕ} {a b d h i j k L m n p q r t u v x y H N A B I J K : ℕ}
set_option maxHeartbeats 2250000

def PrimeraEn (s : ℕ → ℕ) (k i j : ℕ) :=
  i<j ∧ j≤k ∧ Igual s i j k ∧ ∀ a b, a<b → b<j → ¬Igual s a b k

theorem texto : PrimeraEn (bits x) k i j ↔ Primera x k i j := by
  unfold PrimeraEn Primera
  simp only [paridad]

theorem multiplica (g : Marca L d c) (v : L≤K) (e : PrimeraEn s (K/L) i j) :
    PrimeraEn (copia L c s) K (i*L) (j*L) := by
  have b := g.largo
  have p : 0<L := by omega
  exact ⟨Nat.mul_lt_mul_of_pos_right e.1 p,(Nat.le_div_iff_mul_le p).mp e.2.1,
    sube p e.2.2.1,fun r t h y w=>e.2.2.2 _ _ (divide g v w h)
      ((Nat.div_lt_iff_lt_mul p).mpr y) (baja g v w)⟩

theorem baja_par (g : Marca L d c) (v : L≤K) (e : PrimeraEn (copia L c s) K I J) :
    PrimeraEn s (K/L) (I/L) (J/L) := by
  have b := g.largo
  have p : 0<L := by omega
  refine ⟨divide g v e.2.2.1 e.1,Nat.div_le_div_right e.2.1,baja g v e.2.2.1,?_⟩
  intro i j h t r
  have z := Nat.mul_lt_mul_of_pos_right t p
  exact e.2.2.2 _ _ (Nat.mul_lt_mul_of_pos_right h p)
    (z.trans_le (Nat.div_mul_le_self J L)) (sube p r)

theorem exacta (g : Marca L d c) (v : L≤K) :
    PrimeraEn (copia L c s) K I J ↔
    ∃ i j, PrimeraEn s (K/L) i j ∧ I = i*L ∧ J=j*L := by
  constructor
  · intro e
    have a := baja_par g v e
    have u := multiplica g v a
    have z : J=J/L*L := le_antisymm (le_of_not_gt
      (fun t=>e.2.2.2 _ _ u.1 t u.2.2.1)) (Nat.div_mul_le_self ..)
    have t := fase g v e.2.2.1
    refine ⟨_,_,a,?_,z⟩
    have k := Nat.mod_add_div I L
    have m := Nat.mod_add_div J L
    rw [mul_comm (I/L)]
    rw [mul_comm (J/L)] at z
    omega
  rintro ⟨i,j,e,rfl,rfl⟩
  exact multiplica g v e

theorem sin_pareja (g : Marca L d c) (v : L≤K) :
    (¬∃ I J, PrimeraEn (copia L c s) K I J) ↔ ¬∃ i j, PrimeraEn s (K/L) i j := by
  exact not_congr ⟨fun ⟨_,_,e⟩=>⟨_,_,baja_par g v e⟩,
    fun ⟨_,_,e⟩=>⟨_,_,multiplica g v e⟩⟩

end CodexBAmpliarTodasLasPrimerasParejas
#print axioms CodexBAmpliarTodasLasPrimerasParejas.texto
#print axioms CodexBAmpliarTodasLasPrimerasParejas.multiplica
#print axioms CodexBAmpliarTodasLasPrimerasParejas.baja_par
#print axioms CodexBAmpliarTodasLasPrimerasParejas.exacta
#print axioms CodexBAmpliarTodasLasPrimerasParejas.sin_pareja
