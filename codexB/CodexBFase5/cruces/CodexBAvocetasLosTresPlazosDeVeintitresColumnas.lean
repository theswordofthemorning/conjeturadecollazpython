import CodexBAvocetasElPlazoDeLasCuatroLlegadas

/- Codex B · R1053 · Avocetas. Cálculo certificado de la racha inicial y de los tres plazos de toda columna con la misma firma, a cualquier altura. -/
namespace CodexBAvocetasLosTresPlazosDeVeintitresColumnas
open Salidas (T iterar sumar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasLaFirmaDelSufijo (Firma)
open CodexBAvocetasElMismoTramoCadaVuelta (valor)
open CodexBAvocetasCertificado (Cuatro Juntas izq der)
open CodexBEncuentroDieciseis (continua)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y i j h d k p q r w : ℕ}
open CodexBAvocetasUnEncuentroAntesDeLaAltura (Evita Separadas exacto)
open CodexBAvocetasDecision (acierta lectura)
open CodexBRedDePlazo (evita sin)
open CodexBAvocetasDosFases (uno)
variable {v : Cuatro}
open CodexBAvocetasElPlazoDeLasCuatroLlegadas (cuatro Libres comprueba certificado reparto)
open CodexBAvocetasCertificado (prueba exacta)
open Reinicios (peso)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def hasta (p : ℕ) := if p=0 then 36 else if p=1 then 115 else if p=2 then 57 else 37
def plazo (k : ℕ) := if k=2 then 76 else 109

theorem base : ∀ j≤22, Firma 20 (614402+j) 8 3845 := by
  have b : ∀ j<23, 614402+j<2^20 ∧ peso 20 (614402+j)=8 ∧ iterar 20 (614402+j)=3845 :=
    by decide +kernel
  intro j t
  have a := b j (by omega)
  exact ⟨a.1,a.2.1,a.2.2⟩

theorem libres : Libres (cuatro 8 3845) :=
  certificado (h:=hasta) (by decide +kernel)

theorem tiempos : ∀ k<3, prueba k (plazo k) (cuatro 8 3845)=true :=
  by decide +kernel

theorem puntos : iterar 20 3845=74 ∧ iterar 21 23528=74 ∧
    iterar 76 10406=425 ∧ iterar 18 16967=425 := by decide +kernel

theorem tres (f : Firma d i 8 3845) (a : k<3) :
    Juntas k q (numero 0 1 d i) ↔ d+plazo k≤q := by
  have h := exacta (tiempos k a) 0 (q-d)
  have r : CodexBAvocetasCertificado.copia 0 (cuatro 8 3845)=cuatro 8 3845 := by
    funext j
    simp [CodexBAvocetasCertificado.copia]
  rw [r,zero_add] at h
  rw [reparto f libres a,h]
  unfold plazo
  split <;> omega

theorem mejor (f : Firma d i 8 3845) :
    acierta q (numero 0 1 d i)=true ↔ d+76≤q := by
  rw [lectura]
  constructor
  · rintro ⟨k,a,t⟩
    have b := (tres f a).mp t
    unfold plazo at b
    split at b <;> omega
  exact fun t=>⟨2,by decide,(tres f (by decide : 2<3)).mpr t⟩

end CodexBAvocetasLosTresPlazosDeVeintitresColumnas
#print axioms CodexBAvocetasLosTresPlazosDeVeintitresColumnas.base
#print axioms CodexBAvocetasLosTresPlazosDeVeintitresColumnas.libres
#print axioms CodexBAvocetasLosTresPlazosDeVeintitresColumnas.tiempos
#print axioms CodexBAvocetasLosTresPlazosDeVeintitresColumnas.puntos
#print axioms CodexBAvocetasLosTresPlazosDeVeintitresColumnas.tres
#print axioms CodexBAvocetasLosTresPlazosDeVeintitresColumnas.mejor
