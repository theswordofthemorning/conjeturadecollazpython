import CodexBAvocetasQueParidadPermiteLaLlegada

/- Codex B · R1007 · Avocetas. Con dos impares o más y a lo sumo cuatro pares, la última llegada fuerza un último paso impar. Su mitad obliga a quitar un par. -/
namespace CodexBAvocetasCuatroParesNoAlcanzan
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

theorem cuatro (v : 2≤w) (g : d+1≤w+4) (f : Firma d i w x) (p : Paso w x 0 (U w)) :
    False := by
  have a := fin w
  have b := nueve v
  rw [par] at p
  have l : x%9=7 := by omega
  obtain ⟨j,r,u,t⟩ := termina f v (.inl (by omega))
  have e : r%9=5 := by omega
  obtain ⟨k,s,q,o⟩ := termina u v (.inr e)
  have c : s%9=1 := by omega
  obtain ⟨m,z,h,n⟩ := termina q v (.inl (by omega))
  have := ancho h
  rw [show d-1-1-1=w by omega] at h
  have := completa h
  omega

theorem ultimo (f : Firma d i w x) (p : Paso w x 1 (U (w+1))) : x=U w := by
  have a := fin (w+1)
  have b := fin w
  have l := limite f
  rw [pow_succ] at a
  rw [non] at p
  omega

theorem anteultimo (f : Firma d i w x) (p : Paso w x 0 (V w)) : x=U w := by
  have a := mitad w
  have b := fin w
  have l := limite f
  rw [par] at p
  omega

theorem nunca (p : Paso w x 1 (V (w+1))) : False := by
  have a := mitad (w+1)
  rw [pow_succ] at a
  rw [non] at p
  omega

end CodexBAvocetasCuatroParesNoAlcanzan
#print axioms CodexBAvocetasCuatroParesNoAlcanzan.cuatro
#print axioms CodexBAvocetasCuatroParesNoAlcanzan.ultimo
#print axioms CodexBAvocetasCuatroParesNoAlcanzan.anteultimo
#print axioms CodexBAvocetasCuatroParesNoAlcanzan.nunca
