import CodexBAvocetasUnCortePosteriorQueSirveSiempre

/- Codex B · R1492 · Avocetas. Para d positivo hay un ganador en plazo al final de cada bloque completo de largo dos elevado a d. -/
namespace CodexBAvocetasColumnasGarantizadasEnCadaBloque
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasDosSumandosParaLaImagen (destinos pesadas corte)
open CodexBAvocetasLasDosRazonesDeLaImagen (poco)
open CodexBAvocetasCuantasSalidasPuedeTenerUnPiso (muchas)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence precede)
open CodexBAvocetasElSumandoDeLaColumna (ultimo)
open CodexBAvocetasLasPrimerasImagenesMaximas (pleno)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo positivo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
variable {P R U₀ X₀ Z₀ : Finset ℕ}
open CodexBAvocetasLosPrimerosPasosDeVariasOrbitas (tramos esta)
open CodexBAvocetasCuantoPuedeCubrirUnaFamilia (Visitan cubre)
open CodexBAvocetasDosListasParaElMismoDestino (conPlazo libres con sin menos visita)
open CodexBAvocetasLaComparacionSinRelojParaElSocio (compara)
open CodexBAvocetasLaImagenDeBloquesEnteros (mapa)
open CodexBAvocetasUnCortePosteriorQueSirveSiempre (plazo escala)

theorem extremo (p : 0<d) (q : 0<x) (l : 2^d*x≤N) :
    2^d*x-1∈conPlazo d N := by
  have b := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤d from p)
  have v := Nat.le_mul_of_pos_right (2^d) q
  exact con.mpr ⟨⟨by omega,by omega⟩,pleno (b:=x) (by omega)⟩

theorem cuenta (p : 0<d) (l : 2^d*M≤N) : M≤(conPlazo d N).card := by
  let f := fun i=>2^d*(i+1)-1
  have a : (range M).image f⊆conPlazo d N := by
    intro y t
    obtain ⟨i,b,rfl⟩ := mem_image.mp t
    exact extremo p (Nat.succ_pos _) ((Nat.mul_le_mul_left _ (mem_range.mp b)).trans l)
  have h : Set.InjOn f ↑(range M) := by
    intro i _ j _ e
    have u : 0<2^d*(i+1) := by positivity
    have v : 0<2^d*(j+1) := by positivity
    dsimp [f] at e
    have q : 2^d*(i+1)=2^d*(j+1) := by omega
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^d) q)
  have t := card_le_card a
  rwa [card_image_of_injOn h,card_range] at t

theorem bloques (p : 0<d) (t : d≤H) (l : M*2^H≤N) :
    M*2^H≤2^d*(conPlazo d N).card := by
  have e : M*2^H=2^d*(M*2^(H-d)) := by
    rw [mul_left_comm (2^d),←pow_add,Nat.add_sub_of_le t]
  rw [e] at l ⊢
  exact Nat.mul_le_mul_left _ (cuenta p l)

end CodexBAvocetasColumnasGarantizadasEnCadaBloque
#print axioms CodexBAvocetasColumnasGarantizadasEnCadaBloque.extremo
#print axioms CodexBAvocetasColumnasGarantizadasEnCadaBloque.cuenta
#print axioms CodexBAvocetasColumnasGarantizadasEnCadaBloque.bloques
