import CodexBAvocetasTodasLasExcepcionesTempranasVuelven

/- Codex B · R1073 · Avocetas. Sin estimaciones externas, para decidir si un peso w acierta a tiempo en alguna altura basta consultar el nivel 11w. Todo peso que pasa la prueba reaparece en todas las alturas siguientes. -/
namespace CodexBAvocetasUnaAlturaDecideCadaPesoTemprano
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
open CodexBAvocetasElCatalogoDelPlazoTemprano (fila Registro ramas igual consulta)
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas todas)
open CodexBAvocetasCuatroPasosPorPesoAdicional (aumenta)
open CodexBAvocetasLaDistanciaDeDosVecinos (unitario)
open CodexBAvocetasCincoNivelesDeMargen (ceros eleva)
open CodexBAvocetasTodaDireccionSeRealiza (Admisible Realiza realiza)
open CodexBAvocetasElMismoPerfilEnTodasLasAlturas (Acierta Mismo acotada perfil copia)
open CodexBAvocetasTodasLasExcepcionesTempranasVuelven (todos)
open CodexBAvocetasCopias (conserva)

def Hay (d w : ℕ) := ∃ i, 0 < i ∧ i<2^d ∧ peso d i=w ∧ Temprana d i

def prueba (w : ℕ) := (List.range (2^(11*w))).any fun i=>
  decide (0 < i) && decide (peso (11*w) i=w) && acierta (11*w) (numero 0 1 (11*w) i)

theorem sube (g : Hay d w) (l : d≤e) : Hay e w := by
  obtain ⟨u,r⟩ := Nat.exists_eq_add_of_le l
  rw [add_comm] at r
  subst e
  obtain ⟨i,p,b,h,t⟩ := g
  have a : numero 0 1 (u+d) (2^u*i)=fun k=>2^u*numero 0 1 d i k := by
    funext k
    rw [igual,igual]
    unfold rama
    rw [pow_add,mul_add,mul_assoc]
  have y : 2^u*i<2^(u+d) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left b (by positivity)
  refine ⟨2^u*i,by positivity,y,?_,?_⟩
  · rw [suma,(ceros ..).1,(ceros ..).2,zero_add,h]
  unfold Temprana
  rw [a,lectura]
  obtain ⟨k,v,f,r⟩ := (lectura ..).mp t
  exact ⟨k,v,conserva f u,conserva r u⟩

theorem reduce (g : Hay d w) : Hay (11*w) w := by
  by_cases l : d≤11*w
  · exact sube g l
  obtain ⟨i,p,b,h,t⟩ := g
  obtain ⟨x,a,c,e,f⟩ := todos p b (by omega : 7*w≤d) h.le
    (by omega : 11*w≤11*w+2) (by omega)
  refine ⟨x,a,c,e.symm.trans h,?_⟩
  obtain ⟨k,v,q⟩ := (lectura ..).mp t
  exact (lectura ..).mpr ⟨k,v,((f k v 0).mp ⟨by omega,q⟩).2⟩

theorem lectura_prueba (w : ℕ) : prueba w=true ↔ Hay (11*w) w := by
  simp only [prueba,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,Hay,Temprana]
  constructor
  · rintro ⟨i,b,⟨p,h⟩,g⟩
    exact ⟨i,p,b,h,g⟩
  rintro ⟨i,p,b,h,g⟩
  exact ⟨i,b,⟨p,h⟩,g⟩

theorem alguna (w : ℕ) : (∃ d, Hay d w) ↔ prueba w=true := by
  rw [lectura_prueba]
  exact ⟨fun ⟨_,g⟩=>reduce g,fun g=>⟨_,g⟩⟩

theorem todas (l : 11*w≤d) : Hay d w ↔ prueba w=true := by
  rw [lectura_prueba]
  exact ⟨reduce,fun h=>sube h l⟩

end CodexBAvocetasUnaAlturaDecideCadaPesoTemprano
#print axioms CodexBAvocetasUnaAlturaDecideCadaPesoTemprano.sube
#print axioms CodexBAvocetasUnaAlturaDecideCadaPesoTemprano.reduce
#print axioms CodexBAvocetasUnaAlturaDecideCadaPesoTemprano.lectura_prueba
#print axioms CodexBAvocetasUnaAlturaDecideCadaPesoTemprano.alguna
#print axioms CodexBAvocetasUnaAlturaDecideCadaPesoTemprano.todas
