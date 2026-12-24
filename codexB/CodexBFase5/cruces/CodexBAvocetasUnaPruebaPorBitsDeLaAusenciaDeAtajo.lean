import CodexBAvocetasElPesoEnTodosLosCortesDelPrimerRival

/- Codex B · R1898 · Avocetas. Sobre un extremo suficientemente alto, para detectar un atajo basta recorrer las horas activas y los candidatos que cumplen todas las cotas de peso. -/
namespace CodexBAvocetasUnaPruebaPorBitsDeLaAusenciaDeAtajo
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente Ras limite)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno (Primero)
open CodexBAvocetasUnSoloPesoParaElRivalMasRapido (normal entero)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa)
open CodexBAvocetasSiElRivalLlegaDespuesLaDiferenciaEstaActiva (tarde)
open CodexBAvocetasElPrimerRivalDelPropioDestino (real_cero menor positiva)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (Extremo)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (Dura Atajo misma_respuesta)
open CodexBAvocetasUnPrimerRivalDeLaGuiaNoPuedeEmpatarElReloj (firme)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
open CodexBAvocetasElPesoEnTodosLosCortesDelPrimerRival (anterior presion reloj filtra)

theorem real (m : Inicial n 0 k x) (p : k*2^k<n) : Primero n n k x := by
  refine ⟨menor m.1,by simpa only [iterar] using m.1.1,fun i v a b c=>?_⟩
  have y : i*2^i<n :=
    lt_of_le_of_lt (Nat.mul_le_mul v.le (Nat.pow_le_pow_right (by decide) v.le)) p
  have t := (real_cero y).mp ⟨i,le_rfl,a,b,by simpa only [iterar] using c⟩
  obtain ⟨j,u,r⟩ := t
  exact m.2 j (u.trans_lt v) r

theorem lista (m : Inicial n 0 k x) (p : k*2^k<n) :
    x≤normal n k (minimo k) ∧ 3*(normal n k (minimo k)-x)≤minimo k := by
  rw [←(reloj m).2]
  exact entero (real m p) (positiva m.1)

def Candidato (n k x : ℕ) := Activa k ∧ 0<k ∧
  x≤normal n k (minimo k) ∧ 3*(normal n k (minimo k)-x)≤minimo k ∧
  (∀i≤k,minimo i≤peso i x ∧ peso i x≤minimo k ∧ minimo k+i≤peso i x+k) ∧
  (∀i,0< i → i<k → minimo k<peso i x+minimo (k-i)) ∧ iterar k x=n

theorem controla (p : H*2^H<n) :
    Busca n 0 H ↔ ∃k≤H,∃x,Candidato n k x := by
  constructor
  · intro h
    obtain ⟨k,u,x,v⟩ := existe_inicial h
    obtain ⟨l,r⟩ := lista v
      ((Nat.mul_le_mul u (Nat.pow_le_pow_right (by decide) u)).trans_lt p)
    refine ⟨k,u,x,(reloj v).1,positiva v.1,l,r,fun _ t=>filtra v t,fun _ a b=>?_,?_⟩
    · rw [←(reloj v).2];exact presion v a b
    simpa only [iterar] using v.1.1
  rintro ⟨k,l,x,_,a,_,_,f,_,e⟩
  have v := le_antisymm (f k le_rfl).2.1 (f k le_rfl).1
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  refine ⟨i+1,l,x,by rw [e,iterar],Or.inl ?_⟩
  have t := (piso (i+1)).lt_of_ne (distinta _ _)
  rw [v]
  simpa only [peso,pow_zero,one_mul,mul_one] using t

theorem veredicto (h : Extremo (H+1) n) (p : H*2^H<n) :
    Dura H ↔ ¬∃k≤H,∃x,Candidato n k x := by
  rw [←controla p]
  exact ⟨fun f=>f n h,fun t y e u=>t ((misma_respuesta e h).mp u)⟩

end CodexBAvocetasUnaPruebaPorBitsDeLaAusenciaDeAtajo
#print axioms CodexBAvocetasUnaPruebaPorBitsDeLaAusenciaDeAtajo.real
#print axioms CodexBAvocetasUnaPruebaPorBitsDeLaAusenciaDeAtajo.lista
#print axioms CodexBAvocetasUnaPruebaPorBitsDeLaAusenciaDeAtajo.controla
#print axioms CodexBAvocetasUnaPruebaPorBitsDeLaAusenciaDeAtajo.veredicto
