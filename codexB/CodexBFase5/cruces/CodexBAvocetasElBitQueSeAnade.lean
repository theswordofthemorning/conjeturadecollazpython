import CodexBAvocetasLasSieteFirmas

/- Codex B · R1009 · Avocetas. La firma de un representante concreto en el piso siguiente decide el bit añadido por la izquierda al escribir el índice en binario. -/
namespace CodexBAvocetasElBitQueSeAnade
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasElPrimerParAntesDeUnImpar (Inicio Favorable Buena alarga inicio conserva rompe todos)
open CodexBAvocetasLosDosExtremosDeUnaFirma (U V fin mitad par non extiende divide cambia vacia llena inicial)
open CodexBAvocetasLosComienzosQueSeReordenan (vuelve solo fila intermedio siguiente seis)
open CodexBAvocetasElCatalogoDeLasSieteFirmas (Borde Lista clasifica)
open CodexBAvocetasQueParidadPermiteLaLlegada (tres nueve unidad extremos termina completa)
open CodexBAvocetasCuatroParesNoAlcanzan (cuatro ultimo anteultimo nunca)
open CodexBAvocetasLasSieteFirmas (bajo impide exacto ceros existe ocurre)

theorem nulo (f : Firma d i 0 y) : i=0 := by
  have l := limite f
  rw [pow_zero] at l
  have t : iterar d i=0 := f.valor.trans (by omega)
  clear l f
  induction d generalizing i with
  | zero => rwa [iterar] at t
  | succ d ih =>
    rw [iterar] at t
    have q := ih t
    rw [T] at q
    split at q <;> omega

theorem agrega (h : Firma d i w y) (t : k≤1) :
    Firma (d+1) (i+2^d*k) (w+(y+3^w*k)%2) (T (y+3^w*k)) := by
  constructor
  · have l := h.bajo
    have g : 2^d*k≤2^d := by simpa using Nat.mul_le_mul_left (2^d) t
    rw [pow_succ]
    omega
  · rw [partes,(alzar ..).1,(alzar ..).2,h.cuenta,h.valor]
  rw [sumar,(alzar ..).1,h.cuenta,h.valor,iterar,iterar]

theorem quita (h : Firma (d+1) i w y) :
    ∃ j k u x, Firma d j u x ∧ k≤1 ∧ i=j+2^d*k ∧
      w=u+(x+3^u*k)%2 ∧ T (x+3^u*k)=y := by
  have a := h.bajo
  rw [pow_succ] at a
  let k := i/2^d
  have t : k≤1 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [mul_comm]))
  obtain ⟨j,u,x,_,f,_,_,_,g⟩ := baja h
  have q := agrega f t
  change i=j+2^d*k at g
  refine ⟨j,k,u,x,f,t,g,?_,?_⟩
  · rw [←h.cuenta,g,q.cuenta]
  rw [←h.valor,g,q.valor]

theorem alto (h : Firma d j u x) (k : ℕ) (e : T (x+3^u*k)=z) (p : (x+3^u*k)%2=1)
    (b : z=U (u+1)) : k=1 ∧ x=U u := by
  have l := limite h
  rw [T,ite_eq_right (by omega)] at e
  have a := fin (u+1)
  rw [pow_succ] at a
  have v := fin u
  have t : 3^u*k<3^u*2 := by omega
  have r := Nat.lt_of_mul_lt_mul_left t
  interval_cases k
  · rw [mul_zero] at e;omega
  rw [mul_one] at e
  omega

end CodexBAvocetasElBitQueSeAnade
#print axioms CodexBAvocetasElBitQueSeAnade.nulo
#print axioms CodexBAvocetasElBitQueSeAnade.agrega
#print axioms CodexBAvocetasElBitQueSeAnade.quita
#print axioms CodexBAvocetasElBitQueSeAnade.alto
