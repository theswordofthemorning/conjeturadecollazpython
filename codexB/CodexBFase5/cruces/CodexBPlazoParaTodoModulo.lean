import CodexBElevarLaPosicion

/- Codex B · Se puede fijar de una sola vez la fecha y el peso sobre
   todas las clases de un módulo arbitrario, para todo destino ajeno a los múltiplos de tres. -/
namespace CodexBPlazoParaTodoModulo
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBSemillaDeProgresion (B C Semilla)
open CodexBVentanaTernaria (largo potencia)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {a M h q d p z n P k s Q L w v x y : ℕ}
set_option maxHeartbeats 1600000

def Elegido (M h q d p L a w x : ℕ) :=
    x%M=a ∧ peso d x=p ∧ iterar (d+L) x=w ∧ peso (d+L) x=p+1 ∧
    ∃ A n i, A<C p h q ∧ i<L ∧ B d h q*n≤x ∧ x<B d h q*(n+1) ∧
      3*(A+C p h q*n)+2^i=2^L*w

theorem concluye (t : Semilla a M h q d p z) (l : 6*C p h q≤2^L)
    (u : w%3≠0) (f : ∃ i<L, 3*z+2^i ≡ 2^L*w [MOD 3^(p+h+1)*q]) :
    ∃ x, Elegido M h q d p L a w x := by
  obtain ⟨i,r,g⟩ := f
  have b := CodexBSemillaDeProgresion.cota t
  have m : 3*z+2^i≤2^L*w := by
    have y : 2*2^i≤2^L := by rw [←pow_succ']; exact Nat.pow_le_pow_right (by decide) r
    have a := Nat.le_mul_of_pos_right (2^L) (by omega : 0<w)
    omega
  obtain ⟨n,e⟩ := (Nat.modEq_iff_dvd' m).mp g
  have v : 3*(z+C p h q*n)+2^i=2^L*w := by
    rw [show 3^(p+h+1)*q*n=3*(C p h q*n) by unfold C;rw [pow_succ];ring] at e
    rw [mul_add];omega
  obtain ⟨x,j,y,g₁,g₂,g₃⟩ := CodexBSemillaDeProgresion.replica t n
  obtain ⟨r₁,r₂⟩ := CodexBUnImparEnFechaFija.recorre v r
  refine ⟨x,j,g₁,?_,?_,z,n,i,b,r,g₂,g₃,v⟩
  · rw [sumar,y,r₁]
  rw [Cota.sumaPeso,y,g₁,r₂]

theorem coloca (l : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q)
    (b : 0<s) (g : Nat.Coprime 3 s) (f : q.totient=3^k*s) (m : k≤p+h)
    (h₁ : largo (p+h)*s≤L) (h₂ : 6*C p h q≤2^L)
    (t : ∀ r, ∃ y, Semilla a M h q d p y ∧ y ≡ r [MOD q] ∧ 3^k∣y+1)
    (u : w%3≠0) : ∃ x, Elegido M h q d p L a w x := by
  have H := CodexBPasoTernario.unidad w u L
  obtain ⟨j,v,e⟩ := potencia (by omega : (2^L*w+3)%3≠0) k
  obtain ⟨r,_,t₀⟩ := CodexBDosOrdenesUnPeso.fija l c (2^j) (2^L*w)
  obtain ⟨y,t₁,t₂,t₃⟩ := t r
  have a₁ : 3*y≤2^L*w := by
    have := CodexBSemillaDeProgresion.cota t₁
    have := Nat.le_mul_of_pos_right (2^L) (by omega : 0<w)
    omega
  obtain ⟨i,r₁,r₂⟩ := CodexBElevarLaPosicion.compatible o c b g f m v e
    (((t₂.mul_left 3).add_right _).trans t₀) t₃ H a₁
  exact concluye t₁ h₂ u ⟨i,r₁.trans_le h₁,r₂⟩

theorem orden (g : w<v) (r : 6*C p h q≤2^L)
    (e : Elegido M h q d p L a w x) {a' : ℕ} (f : Elegido M h q d p L a' v y) :
    x<y := by
  obtain ⟨_,_,_,_,A,n,i,_,_,_,h₁,g₁⟩ := e
  obtain ⟨_,_,_,_,U,m,j,e₂,r₂,l₂,_,g₂⟩ := f
  have b := Nat.mul_le_mul_left (2^L) g
  rw [Nat.mul_succ] at b
  have c : 2*2^j≤2^L := by rw [←pow_succ'];exact Nat.pow_le_pow_right (by decide) r₂
  have n₁ : n<m := by
    by_contra! l
    have z := Nat.mul_le_mul_left (C p h q) l
    have k := (Nat.le_add_right _ (2^i)).trans g₁.le
    clear g₁ g
    omega
  exact h₁.trans_le ((Nat.mul_le_mul_left _ n₁).trans l₂)

theorem umbral (d h q k s : ℕ) :
    ∃ L, largo (d+(q-1)+k+h)*s≤L ∧ 6*C (d+(q-1)+k) h q≤2^L := by
  let L := max (largo (d+(q-1)+k+h)*s) (6*C (d+(q-1)+k) h q)
  exact ⟨L,le_max_left _ _,(le_max_right _ _).trans (Nat.lt_pow_self (by decide : 1<2)).le⟩

end CodexBPlazoParaTodoModulo
#print axioms CodexBPlazoParaTodoModulo.concluye
#print axioms CodexBPlazoParaTodoModulo.coloca
#print axioms CodexBPlazoParaTodoModulo.orden
#print axioms CodexBPlazoParaTodoModulo.umbral
