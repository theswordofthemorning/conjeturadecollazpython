import CodexBAvocetasSoloUnaBandaParaLaReunionASeis

/- Codex B · R1964 · Avocetas. Dos visitas a la banda de seis con separación positiva a lo sumo 27 sólo pueden distar 19 o 27. El cociente estricto de los extremos descarta la separación de ocho. -/
namespace CodexBAvocetasDosRotacionesEnLaBandaDeSeis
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
open CodexBAvocetasLaReunionASeisEmpiezaEnTreintaYTres (origen Banda tabla cita demora perfil comun)
open CodexBAvocetasSoloUnaBandaParaLaReunionASeis (izquierda derecha intervalo necesita si_y_solo_si)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (orden)

def retorno (i : ℕ) := Banda (escala i)

theorem mueve (t : 1≤escala i*factor s w) (u : escala i*factor s w<3) :
    escala (i+s)=escala i*factor s w := by
  unfold escala at t u ⊢
  rw [←CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos.suma] at t u ⊢
  rw [factor,one_le_div (by positivity)] at t
  rw [factor,div_lt_iff₀ (by positivity),mul_comm (3:ℚ)] at u
  have a : 3^(inferior i+w)≤2^(i+s) := by exact_mod_cast t
  have b : 2^(i+s)<3^(inferior i+w+1) := by rw [pow_succ];exact_mod_cast u
  have p := (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp (a.trans_lt (bajo _).2)
  have q := (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp ((bajo _).1.trans_lt b)
  rw [show inferior (i+s)=inferior i+w by omega]

theorem salto (i s : ℕ) : ∃w≤s,escala (i+s)=escala i*factor s w := by
  have t : inferior (i+s)≤ inferior i+s := by
    induction s with
    | zero => simp
    | succ s ih =>
      have a := CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo.siguiente (i+s)
      rw [←Nat.add_assoc]
      unfold inferior at *
      omega
  obtain ⟨w,tv⟩ := Nat.exists_eq_add_of_le (orden (show i≤ i+s by omega))
  refine ⟨w,by omega,?_⟩
  rw [escala,escala,tv,CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos.suma]

set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem corta : ∀s ∈ range 28,∀w ∈ range 28,
    0<s → 243*3^w<256*2^s → 243*2^s<256*3^w → s=19 ∨ s=27 := by decide +kernel

theorem distancia (h : retorno i) (g : retorno (i+s)) (p : 0<s) (q : s≤27) :
    s=19 ∨ s=27 := by
  obtain ⟨w,b,e⟩ := salto i s
  unfold retorno Banda at h g
  rw [e] at g
  have v : 0<factor s w := by unfold factor;positivity
  have a : 243/256<factor s w := by
    linarith only [mul_lt_mul_of_pos_right h.2 v,g.1]
  have c : factor s w<256/243 := by
    linarith only [mul_le_mul_of_nonneg_right h.1 v.le,g.2]
  rw [factor,div_lt_div_iff₀ (by norm_num) (by positivity),mul_comm _ (256:ℚ)] at a
  rw [factor,div_lt_div_iff₀ (by positivity) (by norm_num),mul_comm _ (243:ℚ)] at c
  exact corta s (mem_range.mpr (by omega)) w (mem_range.mpr (by omega))
    p (by exact_mod_cast a) (by exact_mod_cast c)

end CodexBAvocetasDosRotacionesEnLaBandaDeSeis
#print axioms CodexBAvocetasDosRotacionesEnLaBandaDeSeis.mueve
#print axioms CodexBAvocetasDosRotacionesEnLaBandaDeSeis.salto
#print axioms CodexBAvocetasDosRotacionesEnLaBandaDeSeis.corta
#print axioms CodexBAvocetasDosRotacionesEnLaBandaDeSeis.distancia
