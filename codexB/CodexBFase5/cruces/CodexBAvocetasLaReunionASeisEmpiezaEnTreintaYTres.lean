import CodexBAvocetasCopiarYProlongarLaReunionConTodosSusPesos

/- Codex B · R1962 · Avocetas. La pareja de control a distancia seis se reúne en 33 pasos con 21 impares. Esta palabra realiza todo el intervalo desde 1024 sobre 729 incluido hasta 262144 sobre 177147 excluido. -/
namespace CodexBAvocetasLaReunionASeisEmpiezaEnTreintaYTres
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto decide_pesos)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior bajo)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (escala Franja limites)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio (cuando unica)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (Junta misma extiende)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre)
open CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte (excluye ninguna)
open CodexBAvocetasUnaSolaTrayectoriaDeLargoDobleParaTodasLasFases (Centro fila lado)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasCopiarYProlongarLaReunionConTodosSusPesos (inicial despues traslada recorta)

set_option maxRecDepth 9000
set_option maxHeartbeats 6000000

def origen := 2562689529
def Banda (α : ℚ) := 1024/729≤α ∧ α<262144/177147

theorem tabla : ∀i ∈ range 34,
    729*2^i≤1024*3^peso i origen ∧
    262144*3^peso i origen≤531441*2^i ∧
    peso i origen≤peso i (origen+6) := by decide +kernel

theorem cita : iterar 33 origen=3120703355 ∧ iterar 33 (origen+6)=3120703355 ∧
    peso 33 origen=21 ∧ peso 33 (origen+6)=21 := by decide +kernel

theorem demora : iterar 32 origen≠iterar 32 (origen+6) := by decide +kernel

theorem perfil (v : Banda α) : Franja α 33 origen := by
  unfold Banda at v
  refine ⟨by linarith,by linarith,fun i t=>?_⟩
  obtain ⟨u,w,_⟩ := tabla i (mem_range.mpr (by omega))
  have a : inversa i origen≤1024/729 := by
    rw [inversa,div_le_div_iff₀ (by positivity) (by norm_num),mul_comm _ (729:ℚ)]
    exact_mod_cast u
  have b : 262144/177147≤3*inversa i origen := by
    rw [inversa,←mul_div_assoc,div_le_div_iff₀ (by norm_num) (by positivity)]
    have c : (262144:ℚ)*3^peso i origen≤531441*2^i := by exact_mod_cast w
    linarith only [c]
  exact ⟨a.trans v.1,v.2.trans_le b⟩

theorem comun : Paralela 33 origen (origen+6) := by
  obtain ⟨a,b,c,d⟩ := cita
  exact ⟨a.trans b.symm,c.trans d.symm,fun i l=>(tabla i (mem_range.mpr (by omega))).2.2⟩

end CodexBAvocetasLaReunionASeisEmpiezaEnTreintaYTres
#print axioms CodexBAvocetasLaReunionASeisEmpiezaEnTreintaYTres.tabla
#print axioms CodexBAvocetasLaReunionASeisEmpiezaEnTreintaYTres.cita
#print axioms CodexBAvocetasLaReunionASeisEmpiezaEnTreintaYTres.demora
#print axioms CodexBAvocetasLaReunionASeisEmpiezaEnTreintaYTres.perfil
#print axioms CodexBAvocetasLaReunionASeisEmpiezaEnTreintaYTres.comun
