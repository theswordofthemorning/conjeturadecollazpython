import CodexBAvocetasUnEncuentroAntesDeLaAltura

/- Codex B · R1052 · Avocetas. Una firma sin visitas entre sus cuatro llegadas determina exactamente cada uno de los tres plazos. Hay un certificado finito cuando las llegadas alcanzan el ciclo usual. -/
namespace CodexBAvocetasElPlazoDeLasCuatroLlegadas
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

def cuatro (w y : ℕ) : Cuatro := fun j=>y+3^w*j
def Libres (v : Cuatro) := ∀ p<4, ∀ j<4, p≠j → Evita (v p) (v j)

def comprueba (v h : Cuatro) :=
  (List.range 4).all fun p=>decide (iterar (h p) (v p)=1) &&
    (List.range 4).all fun j=>decide (p=j) || (decide (2<v j) && evita (h p) (v p) (v j))

theorem certificado {h : Cuatro} (a : comprueba v h=true) : Libres v := by
  simp only [comprueba,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq] at a
  intro p b j c e t
  obtain ⟨g,r⟩ := a p b
  obtain ⟨l,f⟩ := (r j c).resolve_left e
  rcases le_total t (h p) with u|u
  · exact sin f u
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [sumar,g,(uno k).1]
  omega

theorem par (f : Firma d i w y) (g : Libres (cuatro w y)) (a : p<4) (b : j<4) (e : p≠j) :
    Cita q (numero 0 1 d i p) (numero 0 1 d i j) ↔
      d<q ∧ Cita (q-d) (cuatro w y p) (cuatro w y j) := by
  have t : Separadas (iterar d (numero 0 1 d i p)) (iterar d (numero 0 1 d i j)) := by
    rw [valor f,valor f]
    exact ⟨g p a j b e,g j b p a e.symm⟩
  rw [exacto t,valor f,valor f]
  rfl

theorem reparto (f : Firma d i w y) (g : Libres (cuatro w y)) (a : k<3) :
    Juntas k q (numero 0 1 d i) ↔ d<q ∧ Juntas k (q-d) (cuatro w y) := by
  have b : izq k<4 ∧ der k<4 ∧ izq k≠der k := by unfold izq der;split_ifs <;> omega
  unfold Juntas
  rw [par f g (by decide) (by omega) (by omega),par f g b.1 b.2.1 b.2.2]
  tauto

theorem cuatro_ramas (f : Firma d i w y) (g : Libres (cuatro w y)) :
    acierta q (numero 0 1 d i)=true ↔ d<q ∧ acierta (q-d) (cuatro w y)=true := by
  rw [lectura,lectura]
  constructor
  · rintro ⟨k,a,t⟩
    obtain ⟨l,b⟩ := (reparto f g a).mp t
    exact ⟨l,k,a,b⟩
  rintro ⟨l,k,a,t⟩
  exact ⟨k,a,(reparto f g a).mpr ⟨l,t⟩⟩

end CodexBAvocetasElPlazoDeLasCuatroLlegadas
#print axioms CodexBAvocetasElPlazoDeLasCuatroLlegadas.certificado
#print axioms CodexBAvocetasElPlazoDeLasCuatroLlegadas.par
#print axioms CodexBAvocetasElPlazoDeLasCuatroLlegadas.reparto
#print axioms CodexBAvocetasElPlazoDeLasCuatroLlegadas.cuatro_ramas
