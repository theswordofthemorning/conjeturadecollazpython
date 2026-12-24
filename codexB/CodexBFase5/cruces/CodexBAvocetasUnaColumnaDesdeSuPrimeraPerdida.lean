import CodexBAvocetasPeriodosSinExcepcionPorEncimaDeUno

/- Codex B · R1418 · Avocetas. Si se pierde en un piso, desde el doble ninguna copia alta conserva el destino sin socio menor. -/
namespace CodexBAvocetasUnaColumnaDesdeSuPrimeraPerdida
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaCopiaMenorDelRecord (Elegida test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence todas precede no_baja)
open CodexBAvocetasElUmbralDeLasCopiasAltas (estable)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias (Alcanza refl misma_clase encadena positiva_x)
open CodexBAvocetasElIndiceQueNuncaSeDescarta (Permanente)
open CodexBAvocetasUnaRepeticionDescartaLaRama (inyectiva)
open CodexBAvocetasRamasDeCerosYOrbitasInyectivas (fuga dual)
open CodexBAvocetasUnaFugaDariaInfinitasRamas (sin_tope techo)
open CodexBAvocetasLaFilaDeUnRecord (visita pareja transfiere)
open IgualdadIdentitaria (Identicos identicos_refl identicos_symm identicos_trans LlegaA1 llega_a_1_iff Collatz)
open CodexBIdentidad (shortcut)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}

theorem levanta (h : Permanente n) (d : ℕ) (p : 0<b) : Vence d (n+2^d*b) := by
  have v := (test d n).mp (h d)
  have t := todas (Nat.mod_lt n (by positivity)) v (n/2^d+b) (lt_of_lt_of_le p (Nat.le_add_left ..))
  rwa [mul_add,←add_assoc,Nat.mod_add_div] at t

theorem doble (l : j+j≤d) (p : 0<b) (v : Vence d (n+2^d*b)) : Elegida j n := by
  have a : j≤d := by omega
  have h := precede v a
  have e : n+2^d*b=n%2^j+2^j*(n/2^j+2^(d-j)*b) := by
    rw [mul_add,←add_assoc,Nat.mod_add_div,←mul_assoc,←pow_add,Nat.add_sub_of_le a]
  rw [e] at h
  have t : j<2^(d-j)*b :=
    lt_of_lt_of_le (lt_of_le_of_lt (by omega : j≤d-j) Nat.lt_two_pow_self)
      (Nat.le_mul_of_pos_right _ p)
  have u := t.trans_le (Nat.le_add_left _ (n/2^j))
  exact (test j n).mpr ((estable (Nat.mod_lt n (by positivity)) (lt_of_le_of_lt (Nat.zero_le j) u)
    ((pocos j (n%2^j)).trans u.le)).mp h)

theorem pierde (h : ¬Elegida j n) (l : j+j≤d) (p : 0<b) :
    ¬Vence d (n+2^d*b) := fun v=>h (doble l p v)

end CodexBAvocetasUnaColumnaDesdeSuPrimeraPerdida
#print axioms CodexBAvocetasUnaColumnaDesdeSuPrimeraPerdida.levanta
#print axioms CodexBAvocetasUnaColumnaDesdeSuPrimeraPerdida.doble
#print axioms CodexBAvocetasUnaColumnaDesdeSuPrimeraPerdida.pierde
