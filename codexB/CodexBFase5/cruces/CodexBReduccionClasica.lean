import CodexBFormaReducida

/- Codex B · Misma clasificación para el Collatz clásico.
   Las dos parejas de Omar, sus dos V y su V de reunión comparten
   una forma reducida. -/
namespace CodexBReduccionClasica
open CodexBFormaReducida CodexBPendientesImpares IgualdadIdentitaria Salidas
open CodexBDensidadGao CodexBSaldoRelativo CodexBTrazo Reinicios
variable {x y a b d e D : ℕ}

def Reune (D x y : ℕ) := ∃ i≤D, ∃ j≤D, camino i x=camino j y
def Clasica (x u y v : ℕ) := ∃ D, ∀ n, Reune D (x+u*n) (y+v*n)

theorem recorta (h : Reune D x y) : Cita (D+1) x y := by
  obtain ⟨i,l,j,s,g⟩ := h
  have v (t k : ℕ) : saldo 0 k t≤k := by
    have := Hienas.suma_cuentas k t
    simp [saldo];omega
  have a1 := v x i
  have a2 := v y j
  refine ⟨saldo 0 i x+1,by omega,saldo 0 j y+1,by omega,?_⟩
  rw [avance,avance] at g
  rw [CodexBEncuentroReloj.pasa,CodexBEncuentroReloj.pasa,g]

theorem alarga (h : Cita D x y) : Reune (2*D) x y := by
  obtain ⟨i,l,j,s,g⟩ := h
  have a1 := cota i x
  have a2 := cota j y
  exact ⟨i+peso i x,by omega,j+peso j y,by omega,by rw [CodexBUveReal.atajo,
    CodexBUveReal.atajo,g]⟩

theorem clasica (p : Odd a) (q : Odd b) :
    Clasica x (2^d*a) y (2^e*b) ↔ forma d x a=forma e y b := by
  rw [←exacta p q]
  exact ⟨fun ⟨D,t⟩=>⟨D+1,fun n=>recorta (t n)⟩,fun ⟨D,t⟩=>⟨2*D,fun n=>alarga (t n)⟩⟩

theorem cuatro : forma 9 196 1=(11,27) ∧ forma 9 197 1=(11,27) ∧
    forma 9 204 1=(11,27) ∧ forma 9 205 1=(11,27) ∧ forma 7 148 3=(11,27) ∧
    forma 7 154 3=(11,27) ∧ forma 1 22 27=(11,27) := by decide +kernel

theorem seis : forma 65 94959 9=(22812392,3^48) ∧
    forma 47 192511 (3^14)=(22812392,3^48) ∧
    forma 49 770047 (3^14)=(22812392,3^48) ∧
    forma 50 1540095 (3^14)=(22812392,3^48) ∧
    forma 54 2737947 (3^12)=(22812392,3^48) ∧
    forma 16 2813167 (3^36)=(22812392,3^48) := by decide +kernel

end CodexBReduccionClasica
#print axioms CodexBReduccionClasica.recorta
#print axioms CodexBReduccionClasica.alarga
#print axioms CodexBReduccionClasica.clasica
#print axioms CodexBReduccionClasica.cuatro
#print axioms CodexBReduccionClasica.seis
