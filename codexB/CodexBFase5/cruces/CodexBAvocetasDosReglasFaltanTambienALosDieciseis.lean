import CodexBAvocetasLaSegundaTernaSeReuneEnCinco

/- Codex B · R2140 · Avocetas. Un corte de reloj 52 verifica el
mismo fenómeno en la fila 16. La instancia del padre 51963 se
calcula aquí en el núcleo, con cualquier índice posterior. -/
namespace CodexBAvocetasDosReglasFaltanTambienALosDieciseis
open Salidas (iterar)
open CodexBAvocetasElArbolSeDetienePorAltura (visita libre)
open CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita (Libre antes)
open CodexBAvocetasLaPrimeraVisitaResuelveLaPreguntaDeLaIdentidad (Rango exacta repite)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (Unica modulo)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita)
open CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion (Todos)
open CodexBAvocetasQuitarDeUnaIdentidadElPasoCoprimoConTres (Subregla)
open CodexBAvocetasDosSubprogresionesSiempreDejanUnResto (trito fuera)
open CodexBAvocetasLaSegundaTernaSeReuneEnCinco (base X Y desplaza cada_padre todos)

set_option maxHeartbeats 18000000
set_option maxRecDepth 32768

theorem datos : Rango 36 23 ∧ borde 52<base ∧ borde 53<base := by
  unfold Rango
  decide +kernel

theorem ficha : X 4=15015191497467 ∧ X 4%589824=51963 ∧
    iterar 16 (X 4)=40586793948397 := by decide +kernel

theorem ejemplo : Libre (X 4) 16 52 := by
  apply libre
  rw [ficha.2.2,ficha.1]
  decide +kernel

variable {a i j u v : ℕ}

def inicio (a t : ℕ) := X (a+2048*t)

theorem separa (h : Libre (X a) 16 52) (t : ℕ) :
    Todos (inicio a t) 16 23 ∧ ¬Unica (inicio a t) 16 23 := by
  refine ⟨cada_padre _,?_⟩
  have p : borde (16+36)<X a := datos.2.1.trans_le (Nat.le_add_right ..)
  rw [inicio,←desplaza,repite p datos.1]
  exact fun g=>(exacta p datos.1).mp g h

theorem demora (h : Libre (X a) 16 52) (t : ℕ) {d k : ℕ}
    (l : d≤16) (f : k≤d+37) : ¬Cita (inicio a t) d k := by
  have p : borde (16+36+1) < inicio a t := datos.2.2.trans_le (Nat.le_add_right ..)
  have e := CodexBAvocetasElPrimerPasoTrasElPresupuestoAunNoSirve.libre
    p datos.1 (separa h t).2
  exact antes (K:=37) e l f

theorem dos (h : Libre (X a) 16 52) (p : 0 < i) (q : 0<j)
    (f : Subregla (inicio a u) 16 23 i) (g : Subregla (inicio a v) 16 23 j) :
    ∃r<3,∀t m n : ℕ,r+3*t≠u+i*m ∧ r+3*t≠v+j*n :=
  fuera (trito p (separa h u).2 f) (trito q (separa h v).2 g) u v

theorem padre (t : ℕ) : Todos (inicio 4 t) 16 23 ∧ ¬Unica (inicio 4 t) 16 23 :=
  separa ejemplo t

end CodexBAvocetasDosReglasFaltanTambienALosDieciseis
#print axioms CodexBAvocetasDosReglasFaltanTambienALosDieciseis.datos
#print axioms CodexBAvocetasDosReglasFaltanTambienALosDieciseis.ficha
#print axioms CodexBAvocetasDosReglasFaltanTambienALosDieciseis.ejemplo
#print axioms CodexBAvocetasDosReglasFaltanTambienALosDieciseis.separa
#print axioms CodexBAvocetasDosReglasFaltanTambienALosDieciseis.demora
#print axioms CodexBAvocetasDosReglasFaltanTambienALosDieciseis.dos
#print axioms CodexBAvocetasDosReglasFaltanTambienALosDieciseis.padre
