import CodexBRetornoAscendenteAcotado

/- Codex B · R236. Para una fuga, en CADA precisión hay una
   palabra completa de pendiente expansiva que vuelve al mismo
   dibujo. La misma palabra reaparece arbitrariamente tarde.
   La longitud de la palabra tiene una cota independiente del origen. -/
namespace CodexBVueltaRealEnCadaNivel
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (Dibujo tiempo cuenta mantiene avanza cotas recorta relojes)
open CodexBCincoPorCuatro (cantidad)
open CodexBInduccionEnCincoLetras (positivo)
open CodexBCircuitosSinLimiteDeLetras (Escapa sale)
open CodexBCircuitoQueInsiste (Frecuente fija acaba)
open CodexBMismoDibujoMasArriba (Minimo Sube Plazo techo largo traslada)
open CodexBRetornoAscendenteAcotado (limite desde_abajo)
open CodexBEscalaParaLosRegresos (error)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x w y b d N : ℕ}
set_option maxHeartbeats 1600000

def cota (b : ℕ) := if cantidad b<1636 then limite b else techo b
def Expande (x d : ℕ) := 2^tiempo x d<3^cuenta x d
def Vuelta (w b : ℕ) := ∃ x d, Sitio x ∧ 0<d ∧ d≤cota b ∧
  Dibujo x (U^[d] x) b ∧ Expande x d ∧ Frecuente w x (d+b)

theorem de_subida (p : Sitio x) (h : Sube x b d) (g : 16^d<x) : Expande x d := by
  have a := h.1.trans_le (cotas x d).1
  have t := error p d
  refine (lt_or_gt_of_ne (CodexBDenominadorDelDibujo.distintos a (cuenta x d))).resolve_right ?_
  intro e
  have r := Nat.mul_le_mul_right x (show 3^cuenta x d+1≤2^tiempo x d from e)
  have v := Nat.mul_le_mul_left (2^tiempo x d) h.2.2.le
  rw [add_mul,one_mul] at r
  omega

theorem sube (p : Sitio x) (e : Expande x d) : x<U^[d] x := by
  have t := CodexBLongitudDeUnaCopia.sube (n:=tiempo x d) (positivo p) e
  rwa [avanza] at t

theorem evita (p : Sitio x) (e : Escapa x) : ¬Identicos x 1 := by
  intro h
  obtain ⟨N,t⟩ := acaba p h
  have a : N=N+1 := e ((t N le_rfl).trans (t (N+1) (by omega)).symm)
  omega

theorem acotada (p : Sitio x) (u : Minimo x) (e : Escapa x)
    (a : 2*16^cantidad b≤x) : Plazo x b (cota b) := by
  rw [cota]
  split
  next k => exact desde_abajo p (evita p e) k u
  exact largo p e u a

theorem camino (p : Sitio w) (e : Escapa w) (b N : ℕ) :
    ∃ m i d, N≤m ∧ Minimo (U^[m] w) ∧ i+d≤cota b ∧
      Sube (U^[i+m] w) b d ∧ Expande (U^[i+m] w) d := by
  obtain ⟨n,h⟩ := sale e (2*16^cantidad b+16^cota b+1)
  obtain ⟨m,l,t⟩ := CodexBSeisArranques.fondo w (max n N)
  have v : Minimo (U^[m] w) := by
    intro i
    rw [←Function.iterate_add_apply]
    exact t _ (by omega)
  have g := h m ((le_max_left ..).trans l)
  obtain ⟨i,d,k,a⟩ := acotada (b:=b) (mantiene p m) v (traslada e m)
    (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans g)
  rw [←Function.iterate_add_apply] at a
  refine ⟨m,i,d,(le_max_right ..).trans l,v,k,a,de_subida (mantiene p _) a ?_⟩
  have z := h (i+m) (by omega)
  exact (Nat.pow_le_pow_right (by decide : 0<16) (by omega : d≤cota b)).trans_lt (by omega)

theorem siempre (p : Sitio w) (e : Escapa w) (b : ℕ) : Vuelta w b := by
  obtain ⟨n,t⟩ := fija p (cota b+b)
  obtain ⟨m,i,d,l,_,k,a,g⟩ := camino p e b n
  refine ⟨_,_,mantiene p (i+m),a.1,by omega,a.2.1,g,?_⟩
  intro N
  obtain ⟨j,r,h⟩ := t _ ⟨i+m,by omega,rfl⟩ N
  exact ⟨j,r,recorta h (by omega)⟩

theorem corre (g : Dibujo x y (d+b)) : Dibujo (U^[d] x) (U^[d] y) b := by
  intro i l
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply]
  exact g _ (by omega)

theorem transfiere (p : Sitio x) (q : Sitio y) (t : Dibujo x y (d+b))
    (l : 0<d) (a : Dibujo x (U^[d] x) b) (e : Expande x d) :
    Sube y b d ∧ Expande y d := by
  obtain ⟨r,v⟩ := relojes p q (recorta t (Nat.le_add_right d b))
  rw [Expande,r,v] at e
  exact ⟨⟨l,fun i k=>(t i (by omega)).symm.trans ((a i k).trans (corre t i k)),sube q e⟩,e⟩

end CodexBVueltaRealEnCadaNivel
#print axioms CodexBVueltaRealEnCadaNivel.de_subida
#print axioms CodexBVueltaRealEnCadaNivel.sube
#print axioms CodexBVueltaRealEnCadaNivel.acotada
#print axioms CodexBVueltaRealEnCadaNivel.camino
#print axioms CodexBVueltaRealEnCadaNivel.siempre
#print axioms CodexBVueltaRealEnCadaNivel.transfiere

