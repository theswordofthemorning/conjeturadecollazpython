import CodexBAvocetasLaFranjaQueExigeUnaSubidaMaxima

/- Codex B · R1539 · Avocetas. Cuando tres a la k divide al origen n, ningún x menor aterriza en los intervalos desde C por n hasta antes de C por n más C en k pasos, para ningún C positivo. -/
namespace CodexBAvocetasUnaFranjaInaccesibleDesdeMenores
open Salidas (T iterar sumar)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open CodexBAvocetasLaFechaDelSocioSePuedeCortar (Espera)
open CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta (Estima riesgos fuera)
open CodexBAvocetasUnCorteExplicitoParaCualquierPrecision (corte)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasLaMismaComparacionTrasElTraslado (equivale)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas opuestos)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElErrorDeLosPrimerosBits (diferencia)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLasPrimerasImagenesMaximas (salida antes pleno)
attribute [local irreducible] Reinicios.peso
open CodexBAvocetasElResiduoDeLaImagenSigueDebajo (corto cero)
open CodexBAvocetasLaFranjaQueExigeUnaSubidaMaxima (franja misma)

theorem separa (t : A∣n) (a : y<A) (p : 0<C)
    (l : C*n≤y+A*q) (h : y+A*q<C*(n+1)) (u : B*q<n) : y<C ∧ B*C<A := by
  have v : C*n≤A*q := by
    obtain ⟨j,m⟩ := t
    rw [m,mul_left_comm] at l ⊢
    by_contra! g
    have r : q<C*j := Nat.lt_of_mul_lt_mul_left g
    have w := Nat.mul_le_mul_left A r
    rw [Nat.mul_succ] at w
    omega
  rw [Nat.mul_succ] at h
  refine ⟨by omega,?_⟩
  have c := (Nat.mul_lt_mul_of_pos_left u p).trans_le v
  rw [←mul_assoc,mul_comm C] at c
  exact Nat.lt_of_mul_lt_mul_right c

theorem no_llega (t : 3^k∣n) (p : 0<C) (a : x<n)
    (l : C*n≤ iterar k x) (h : iterar k x<C*(n+1)) : False := by
  obtain ⟨r,b,q,rfl⟩ : ∃r<2^k,∃q,x=r+2^k*q :=
    ⟨_,Nat.mod_lt _ (by positivity),_,(Nat.mod_add_div x _).symm⟩
  rw [(alzar ..).1] at l h
  have z : 3^peso k r∣n := dvd_trans (pow_dvd_pow _ (pocos k r)) t
  obtain ⟨u,v⟩ := separa z (corto b) p l h (by omega : 2^k*q<n)
  have f := (Nat.mul_lt_mul_of_pos_left u (by positivity : 0<2^k)).trans v
  rw [identidad] at f
  have w : r=0 := by
    by_contra! g
    have s := Nat.le_mul_of_pos_right (3^peso k r) (show 0<r by omega)
    omega
  rw [w,cero,pow_zero] at v
  have g : 0<2^k*C := by positivity
  omega

end CodexBAvocetasUnaFranjaInaccesibleDesdeMenores
#print axioms CodexBAvocetasUnaFranjaInaccesibleDesdeMenores.separa
#print axioms CodexBAvocetasUnaFranjaInaccesibleDesdeMenores.no_llega
