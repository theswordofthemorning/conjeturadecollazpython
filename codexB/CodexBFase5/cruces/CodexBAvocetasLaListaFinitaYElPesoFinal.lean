import CodexBAvocetasElExponenteQueNoCambia

/- Codex B · R829 · Avocetas. Una lista finita de orígenes equivale a una cota del peso en d más uno para todas las columnas que se emparejan con cuatro relojes hasta d más cinco. -/
namespace CodexBAvocetasLaListaFinitaYElPesoFinal
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBAvocetasElPesoDeLasDosParejas (ancho)
open CodexBAvocetasLosTresOrigenes (Origen temprana)
open CodexBAvocetasLosTresPesosDelFiltro (tramo mismo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasContraccion (positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

open CodexBAvocetasLosDosRelojesFinales
open CodexBAvocetasCuatroEnProgresion (Cuatro)
variable {K w x p q r s t : ℕ}

open CodexBAvocetasCuandoCoincidenLasPendientes (Igual Local datos limites desfase reduce)
variable {y v m : ℕ}

open CodexBAvocetasDosPosibilidadesLocales (Opciones clasifica segunda)
variable {e : ℕ}

open CodexBAvocetasUnViajeroPorExponente (objetivo prefijo viajero Llega necesario)

open CodexBAvocetasElExponenteQueNoCambia (E tope altura raiz)
open CodexBAvocetasDeLaLlegadaAlTablero (previo suficiente)
open CodexBAvocetasDosCotasParaElExponente (alto bajo acotado)
open CodexBAvocetasVentanaSobreLaFila (Destino)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasLaClasificacionYUnaCuarta (Empareja)
open CodexBAvocetasUnaSumaPorOrigen (Firma valida)

open CodexBAvocetasDeUnOrigenALaFila (instala_destino)
open CodexBAvocetasUnOrigenPorColumna (activa retrocede)
open CodexBAvocetasElPesoDeLasDosParejas (limite)
open CodexBAvocetasLaClasificacionYUnaCuarta (equiv)
open Finset

def Finita := ∃ S : Finset Firma, ∀ a, a∈S ↔ valida a
def Acotados := ∃ H, ∀ K w x, Origen K w x → K≤H
def PesoFinal := ∃ B, ∀ d i, i<2^d → Empareja d i → peso (d+1) (V i)≤B

theorem lista : Finita ↔ Acotados := by
  classical
  constructor
  · rintro ⟨S,h⟩
    exact ⟨S.sup Prod.fst,fun k v y g=>le_sup (f:=Prod.fst) ((h (k,v,y)).mpr g)⟩
  rintro ⟨H,h⟩
  let U : Finset Firma := range (H+1) ×ˢ (range (2*H+10) ×ˢ range (ancho H (2*H+9)))
  refine ⟨U.filter valida,?_⟩
  rintro ⟨k,v,y⟩
  rw [mem_filter]
  refine and_iff_right_of_imp (fun g=>?_)
  have a := h k v y g
  have z : v≤2*k+9 := limite g.1.2.1 g.1.2.2.1 g.1.2.2.2
  have d : ancho k v≤ancho H (2*H+9) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) a))
      (Nat.pow_le_pow_right (by decide) (by omega))
  simpa only [U,mem_product,mem_range] using
    (show k<H+1 ∧ v<2*H+10 ∧ y<ancho H (2*H+9) from
      ⟨by omega,by omega,lt_of_lt_of_le g.1.2.2.1 d⟩)

theorem observa (a : Destino K w x) : ∃ d i, i<2^d ∧ Empareja d i ∧
    peso (d+1) (V i)+2=E K w x := by
  obtain ⟨j,_,_,i,_,l,r⟩ := instala_destino a 0
  have f : activa (j+K) i (j+1) := by
    rw [activa,show j+K+1-(j+1)=K by omega,r.1,r.2]
    exact a
  have g := retrocede l (by omega) f (Nat.zero_le _)
  rw [activa,tsub_zero,peso,iterar] at g
  refine ⟨_,_,l,(equiv l).mpr g,?_⟩
  rw [show j+K+1=j+1+K by omega,Cota.sumaPeso,r.1,r.2,E]

theorem desde (h : Acotados) : ∃ B, ∀ K w x, Destino K w x → E K w x≤B := by
  obtain ⟨H,g⟩ := h
  refine ⟨3*H+11,fun K w x a=>?_⟩
  obtain ⟨k,_,v,y,b,e⟩ := raiz a
  have := g k v y b
  have := tope b.1
  omega

theorem criterio : Finita ↔ PesoFinal := by
  rw [lista]
  constructor
  · intro a
    obtain ⟨B,h⟩ := desde a
    refine ⟨B,fun d i l g=>?_⟩
    have b := h _ _ _ ((equiv l).mp g)
    unfold E at b
    omega
  rintro ⟨B,h⟩
  refine ⟨4*(B+2)+2,fun K w x g=>?_⟩
  obtain ⟨d,i,l,f,e⟩ := observa g.1
  have := h d i l f
  have := altura g
  omega

end CodexBAvocetasLaListaFinitaYElPesoFinal
#print axioms CodexBAvocetasLaListaFinitaYElPesoFinal.lista
#print axioms CodexBAvocetasLaListaFinitaYElPesoFinal.observa
#print axioms CodexBAvocetasLaListaFinitaYElPesoFinal.desde
#print axioms CodexBAvocetasLaListaFinitaYElPesoFinal.criterio
