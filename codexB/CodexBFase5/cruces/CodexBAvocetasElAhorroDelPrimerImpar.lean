import CodexBAvocetasElSumandoDeLaColumna

/- Codex B · R1215 · Avocetas. Si el índice inicial es impar, el primer cargo real es uno y el máximo era dos. Esa unidad se conserva al normalizar los demás cargos. -/
namespace CodexBAvocetasElAhorroDelPrimerImpar
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite partes impar)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste pesado fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista primera_impar testigo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElMayorSaltoEnCadaPeso (avanza salto cargo tramo antes)
open CodexBAvocetasDoceCargosConsecutivos (bloque suma doce)
open CodexBAvocetasUnaUnidadPorPasoImpar (total)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad minimo maximo cero)

theorem primero (u : i<2^d) (v : Resiste d i) (t : i%2=1) (h : k≤d) (r : 0<k) :
    3*extra k i+3^peso k i≤3*cargo (peso k i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases g : k=0
    · subst k
      simp only [extra,iterar,t,peso]
      decide
    have b := ih (by omega) (by omega)
    rw [partes,extra]
    rcases Nat.mod_two_eq_zero_or_one (iterar k i) with l|l
    · rwa [l,ite_eq_left rfl,add_zero]
    rw [l,ite_eq_right (by decide : (1:ℕ)≠0),cargo,pow_succ]
    have s := antes u v (by omega : k≤d)
    omega

theorem bajo (f : Firma d i w y) (v : Resiste d i) (p : 0<w) :
    extra d i<w*3^w := by
  have b := maximo f.bajo v le_rfl
  rw [f.cuenta] at b
  have t := total p
  rw [mul_assoc 4] at t
  have : 0<3^w := by positivity
  omega

theorem ahorro (f : Firma d i w y) (v : Resiste d i) (t : i%2=1) (p : 0<w) :
    12*extra d i+7*3^w≤12*(w*3^w) := by
  have a := pocos d i
  rw [f.cuenta] at a
  have b := primero f.bajo v t le_rfl (by omega)
  rw [f.cuenta] at b
  have c := total p
  rw [mul_assoc 4] at c
  omega

theorem mas_de_medio (f : Firma d i w y) (p : 2≤w) : 3^w<2*extra d i := by
  have b := minimo d i
  rw [f.cuenta] at b
  have c : 2*2^w<3^w := by
    clear f b
    induction w,p using Nat.le_induction with
    | base => decide
    | succ w _ ih =>
      rw [pow_succ,pow_succ]
      omega
  omega

theorem afina (f : Firma d i w y) (v : Resiste d i) (p : 0<w) :
    extra d i/3^w<w ∧ extra d i%3^w<3^w := by
  exact ⟨(Nat.div_lt_iff_lt_mul (by positivity)).mpr (bajo f v p),
    Nat.mod_lt _ (by positivity)⟩

end CodexBAvocetasElAhorroDelPrimerImpar
#print axioms CodexBAvocetasElAhorroDelPrimerImpar.primero
#print axioms CodexBAvocetasElAhorroDelPrimerImpar.bajo
#print axioms CodexBAvocetasElAhorroDelPrimerImpar.ahorro
#print axioms CodexBAvocetasElAhorroDelPrimerImpar.mas_de_medio
#print axioms CodexBAvocetasElAhorroDelPrimerImpar.afina
