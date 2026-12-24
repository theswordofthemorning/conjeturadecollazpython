import CodexBAvocetasDiecinueveVeinteavos

/- Codex B · R1192 · Avocetas. Una firma entra en la lista del piso exactamente si se ve en algún impar y nunca se ve en un par ni en una columna que baje antes del corte o en él. -/
namespace CodexBAvocetasUnSoloBarridoParaLasFirmas
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma partes impar)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista estreno testigo)
open CodexBAvocetasLaListaExactaDeSalidas (Piso criterio escalon)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLaSumaSegunElPesoBinario (solo indice valor suma)
open CodexBAvocetasElPesoDeUnaFirmaDificil (candidatos factor cota)
open CodexBAvocetasCuantasParejasHayEnLaLista (nuevas preguntas cuenta cubre)
open CodexBAvocetasCuantasParejasHayEnLaLista (firma exacta)
open CodexBAvocetasDiecinueveVeinteavos (cota_total)
open CodexBAvocetasLasFirmasNuevasQueResisten (primera_impar)
open CodexBAvocetasElBitQueSeAnade (nulo)
open CodexBAvocetasCincoNivelesDeMargen (eleva)
open CodexBAvocetasCertificado (toca lectura)
open CodexBAvocetasDecision (tablero)

def aguanta (d i : ℕ) :=
  (List.range (d+1)).all fun k=>decide (2^d≤ iterar k (i+2^d*3))

def propone (d : ℕ) :=
  ((range (2^d)).filter fun i=>i%2=1).image (firma d)

def retira (d : ℕ) :=
  ((range (2^d)).filter fun i=>i%2=0 ∨ aguanta d i≠true).image (firma d)

def criba (d : ℕ) := propone d \ retira d

theorem resistencia (d i : ℕ) : aguanta d i=true ↔ Resiste d i := by
  simp only [aguanta,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,decide_eq_true_eq,Resiste]

theorem lectura_firma (l : i∈range (2^d)) (h : firma d i=(w,y)) : Firma d i w y :=
  ⟨mem_range.mp l,congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem retirada (f : Firma d i w y) (l : i%2=0 ∨ ¬Resiste d i) :
    (w,y)∈retira d := by
  apply mem_image.mpr
  exact ⟨i,mem_filter.mpr ⟨mem_range.mpr f.bajo,l.imp_right
    (fun a t=>a ((resistencia ..).mp t))⟩,by rw [firma,f.cuenta,f.valor]⟩

theorem permanece (h : Dificil d w y) : (w,y)∈criba d := by
  obtain ⟨i,f,p,_,_⟩ := testigo h
  apply mem_sdiff.mpr
  refine ⟨mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr f.bajo,p⟩,
    by rw [firma,f.cuenta,f.valor]⟩,?_⟩
  intro l
  obtain ⟨j,v,t⟩ := mem_image.mp l
  obtain ⟨b,c⟩ := mem_filter.mp v
  have g := lectura_firma b t
  have e := primera_impar h.2.1 h.1 g
  exact (c.resolve_left (by omega)) ((resistencia ..).mpr (h.2.2 j g))

theorem dificil (h : (w,y)∈criba d) : Dificil d w y := by
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  obtain ⟨i,l,r⟩ := mem_image.mp a
  obtain ⟨u,v⟩ := mem_filter.mp l
  have f := lectura_firma u r
  refine ⟨?_,⟨⟨_,f⟩,?_⟩,fun j g=>?_⟩
  · by_contra! t
    have z : w=0 := by omega
    subst w
    have := nulo f
    omega
  · cases d with
    | zero => exact Or.inl rfl
    | succ d =>
      right
      rintro ⟨j,g⟩
      exact b (retirada (eleva g 1) (Or.inl (by omega)))
  by_contra k
  exact b (retirada g (Or.inr k))

theorem control (d : ℕ) : criba d=nuevas d := by
  ext ⟨w,y⟩
  rw [exacta]
  exact ⟨dificil,permanece⟩

end CodexBAvocetasUnSoloBarridoParaLasFirmas
#print axioms CodexBAvocetasUnSoloBarridoParaLasFirmas.resistencia
#print axioms CodexBAvocetasUnSoloBarridoParaLasFirmas.lectura_firma
#print axioms CodexBAvocetasUnSoloBarridoParaLasFirmas.retirada
#print axioms CodexBAvocetasUnSoloBarridoParaLasFirmas.permanece
#print axioms CodexBAvocetasUnSoloBarridoParaLasFirmas.dificil
#print axioms CodexBAvocetasUnSoloBarridoParaLasFirmas.control
