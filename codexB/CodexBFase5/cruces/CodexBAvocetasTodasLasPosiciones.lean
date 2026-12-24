import CodexBAvocetasLasDocePosiciones

/- Codex B · R1013 · Avocetas. Desde el séptimo piso basta buscar a seis distancias conocidas del centro y del extremo, más la lista de peso uno. -/
namespace CodexBAvocetasTodasLasPosiciones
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
open CodexBAvocetasElBitQueSeAnade (nulo agrega quita alto)
open CodexBAvocetasLasDosOperacionesDelBorde (impar_final par_final)
open CodexBAvocetasUnImparCadaDosPisos (Bajo unico cuadrado)
open CodexBAvocetasLasDocePosiciones (Posicion Seis una salto derecha centro distancias)

def Fuera (d i : ℕ) := ∃ w y, Firma d i w y ∧ Borde d w y

def Resto (d i : ℕ) := Bajo ((d-1)/2) i ∨ Seis (2^d) i ∨ Seis (2^(d-1)) i

theorem decide_firma (h : Firma d i w y) (p : 0 < i) : Fuera d i ↔ ¬Buena d w y := by
  have v : 1≤w := by
    by_contra! a
    have := nulo (show Firma d i 0 y from (show w=0 by omega) ▸ h)
    omega
  rw [exacto h v]
  constructor
  · rintro ⟨u,x,g,t⟩
    rwa [←h.cuenta,←h.valor,g.cuenta,g.valor]
  exact fun t=>⟨w,y,h,t⟩

theorem posicion (d i : ℕ) (v : 7≤d) : Fuera d i ↔ Resto d i := by
  constructor
  · rintro ⟨w,y,h,s,k,c,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · have t := (derecha s c).mp h
      rcases c with rfl|l
      · left
        rw [show (1+2*k-1)/2=k by omega]
        exact (una ..).mp t
      exact .inr (.inl ((distancias ..).mp ⟨k,l,t⟩))
    have t := (centro s c).mp h
    rcases c with rfl|l
    · left
      rw [show (1+2*k+1-1)/2=k by omega]
      exact (una ..).mp t
    exact .inr (.inr ((distancias ..).mp ⟨k,l,t⟩))
  rintro (t|t|t)
  · let k := (d-1)/2
    have h := (una k i).mpr t
    have e : d=1+2*k ∨ d=1+2*k+1 := by unfold k;omega
    rcases e with a|a
    · rw [a]
      exact ⟨1,U 1,(derecha le_rfl (.inl rfl)).mpr h,le_rfl,k,.inl rfl,.inl ⟨rfl,rfl⟩⟩
    rw [a]
    exact ⟨1,V 1,(centro le_rfl (.inl rfl)).mpr h,le_rfl,k,.inl rfl,.inr ⟨rfl,rfl⟩⟩
  · obtain ⟨k,l,h⟩ := (distancias ..).mpr t
    let w := d-2*k
    have p : 1≤w := by unfold w;omega
    have e : d=w+2*k := by unfold w;omega
    rw [e] at h ⊢
    exact ⟨w,U w,(derecha p (.inr l)).mpr h,p,k,.inr l,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨k,l,h⟩ := (distancias ..).mpr t
  let w := d-1-2*k
  have p : 1≤w := by unfold w;omega
  have e : d=w+2*k+1 := by unfold w;omega
  rw [show d-1=w+2*k by omega] at h
  rw [e]
  exact ⟨w,V w,(centro p (.inr l)).mpr h,p,k,.inr l,.inr ⟨rfl,rfl⟩⟩

end CodexBAvocetasTodasLasPosiciones
#print axioms CodexBAvocetasTodasLasPosiciones.decide_firma
#print axioms CodexBAvocetasTodasLasPosiciones.posicion
