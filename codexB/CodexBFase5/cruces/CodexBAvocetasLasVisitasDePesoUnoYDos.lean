import CodexBAvocetasUnaAlturaDecideCadaPesoTemprano

/- Codex B · R1074 · Avocetas. Salvo para la firma de peso dos y llegada dos, en los dos primeros pesos queda un índice sin pareja posible. Se comprueban los saltos hasta el límite de cada peso. -/
namespace CodexBAvocetasLasVisitasDePesoUnoYDos
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBPendientesImpares (Cita)
open CodexBEncuentroDieciseis (continua)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas izq der)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasContraccion (positivo)
open CodexBAvocetasRecortarElIndice (suelo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPrecioDeNoCoincidir (suma menor)
open CodexBAvocetasCopias (puntas amplia)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b d e i j k l m n p q r s t u v w x y z M : ℕ}
open CodexBAvocetasLasDosVisitasAlCorte (rama fin Salto Reparto Caso llega ordena)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasUmbral (crece)
open CodexBAvocetasElPesoDeUnaVisita (tramo inicial destino recorre total orden maximo)
open CodexBAvocetasUnPesoParaTodaLaZonaTemprana (Temprana Acotados umbral adelanta finito)
open CodexBAvocetasUnSoloVecinoImpar (divide_todo)
open CodexBAvocetasUnSoloPasoEntreLlegadas (coef)
open CodexBAvocetasElTerminoQueSobrevive (Sumas)
variable {W H K : ℕ}
open CodexBAvocetasElSaltoQuePagaUnImpar (paso cuatro interior salto)
open CodexBAvocetasElAdelantoDelSegundoPar (Visita extiende columnas)
open CodexBAvocetasCertificado (Cuatro)
open CodexBAvocetasRecortarLosCuatroRelojes (corta vuelve exacto)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad)
open CodexBAvocetasCincoNivelesDeMargen (ceros eleva)
open CodexBAvocetasLaFirmaDelSufijo (partes)
set_option maxHeartbeats 2600000

def Opcion (w y p q n : ℕ) :=
  (w=2 ∧ y=2 ∧ (p=2 ∧ q=0 ∧ (n=5 ∨ n=7) ∨ p=3 ∧ q=1 ∧ n=3)) ∨
  (y=1 ∧ p≠2 ∧ q≠2) ∨ ((w≠2 ∨ y≠2) ∧ y≠1 ∧ p≠3 ∧ q≠3)

instance (w y p q n : ℕ) : Decidable (Opcion w y p q n) := by unfold Opcion;infer_instance

def control : Bool :=
  (List.range 3).all fun w=>(List.range 9).all fun y=>
    (List.range 4).all fun p=>(List.range 4).all fun q=>(List.range 10).all fun n=>
      decide ((y<3^w ∧ y%3≠0 ∧ p≠q ∧ 0<n ∧ n<4*w+2 ∧
        iterar n (fin w y p)=fin w y q ∧ peso n (fin w y p)≤w) → Opcion w y p q n)

theorem tabla : ∀ w<3, ∀ y<9, ∀ p<4, ∀ q<4, ∀ n<10,
    (y<3^w ∧ y%3≠0 ∧ p≠q ∧ 0<n ∧ n<4*w+2 ∧
      iterar n (fin w y p)=fin w y q ∧ peso n (fin w y p)≤w) → Opcion w y p q n :=
  by
    have h : control=true := by decide +kernel
    simpa only [control,List.all_eq_true,List.mem_range,decide_eq_true_eq] using h

theorem visita (h : 0 < i) (e : i<2^d) (l : peso d i≤2) (u : t≤d)
    (a : p<4) (b : q<4) (f : p≠q) (g : Visita d i t p q n) :
    Opcion (peso d i) (iterar d i) p q n := by
  have k : Salto d i p q n := extiende g u
  have y : Firma d i (peso d i) (iterar d i) := ⟨e,rfl,rfl⟩
  have z := limite y
  have r : 1≤peso d i := by
    have := positivo h d
    by_contra! p
    rw [show peso d i=0 by omega,pow_zero] at z
    omega
  have v : iterar d i<9 := z.trans_le (Nat.pow_le_pow_right (by decide) l)
  have c := maximo k (by omega) h e
  exact tabla _ (by omega) _ v _ a _ b _ (by omega) ⟨z,unidad y r,f,k.1,c,
    destino k,by rw [total k];exact Nat.sub_le ..⟩

theorem par (h : 0 < i) (e : i<2^d) (l : peso d i≤2) (u : t≤d)
    (a : p<4) (b : q<4) (f : p≠q) (g : Cita t (rama d i p) (rama d i q)) :
    ∃ x y n, (x=p ∧ y=q ∨ x=q ∧ y=p) ∧ Visita d i t x y n ∧
      Opcion (peso d i) (iterar d i) x y n := by
  rcases (puntas ..).mp g with ⟨j,z,c⟩|⟨j,z,c⟩
  · have w := CodexBAvocetasElAdelantoDelSegundoPar.ordena f.symm u c z
    exact ⟨_,_,_,.inr ⟨rfl,rfl⟩,w,visita h e l u b a f.symm w⟩
  have w := CodexBAvocetasElAdelantoDelSegundoPar.ordena f u c z
  exact ⟨_,_,_,.inl ⟨rfl,rfl⟩,w,visita h e l u a b f w⟩

end CodexBAvocetasLasVisitasDePesoUnoYDos
#print axioms CodexBAvocetasLasVisitasDePesoUnoYDos.tabla
#print axioms CodexBAvocetasLasVisitasDePesoUnoYDos.visita
#print axioms CodexBAvocetasLasVisitasDePesoUnoYDos.par
