import CodexBInversionDeLaV
import CodexBCapaClasica

/- Codex B · A una V clásica prefijada llegan dos filas completas
   que invierten el orden para todas las parejas entre filas. -/
namespace CodexBDosBloquesEnUnaV
open Salidas (T iterar)
open Reinicios (peso)
open CodexBTrazo (Trazo)
open CodexBBrazosLargos (Brazo coloca)
open CodexBInversionDeLaV (Ajuste existe escala invierte)
open CodexBVisita (paso)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {m y z a b i j p q u v : ℕ}
set_option maxHeartbeats 2600000

structure Invierte (y i j p q a b : ℕ) : Prop where
  grande : a<b
  lugar : 2^j*3^p<2^i*3^q
  izquierdo : Trazo i p a (T y)
  derecho : Trazo j q b (T y)
  primera : 1 ≤ i
  segunda : 1≤j
  impar : iterar (i-1) a=y
  par : iterar (j-1) b=2*T y

theorem efecto (f : y%2=1) : 2*T y=3*y+1 ∧ T y%3≠0 := by
  rw [T,ite_eq_right (by omega)]
  omega

theorem ultimo (f : y%2=1) (g : Trazo i p a y) :
    Trazo (i+1) (p+1) a (T y) := by
  rw [Trazo,paso,CodexBImparesDistintos.peso_uno,g.1,g.2,f]
  exact ⟨rfl,rfl⟩

theorem cruza (f : y%2=1) (g : y%3≠0) (c : 0<m) (L B H : ℕ) :
    ∃ i j p q, Ajuste y i j p q ∧ ∃ K, ∀ k≥K, ∃ u>B, ∃ v>B,
      ∀ l≤L, ∀ r<m, ∀ t≤L, ∀ s<m,
        let a := r+m*(u+l)
        let b := s+m*(v+t)
        a+H<b ∧ Invierte y (k+i+1) (k+j+1) (p+1) q a b := by
  obtain ⟨W,w⟩ := coloca c L B
  obtain ⟨i,j,p,h,q,l,A⟩ := existe (by omega : 0<y) W
  obtain ⟨_,U,e⟩ := w p h y g
  obtain ⟨C,V,t⟩ := w q l (T y) (efecto f).2
  refine ⟨i,j,p,q,A,U+V+3^(p+1)*3^q*(C+H),fun k m₁=>?_⟩
  obtain ⟨u,E,a⟩ := e (k+i) (by omega)
  obtain ⟨v,F,b⟩ := t (k+j+1) (by omega)
  refine ⟨u,E,v,F,fun l l₁ r r₁ d d₁ s s₁=>?_⟩
  have G := (a l l₁ r r₁).trazo
  have Y := b d d₁ s s₁
  have o := invierte (L:=H) A (efecto f).1 G Y
    ((show 3^(p+1)*3^q*(C+H)≤k by omega).trans Nat.lt_two_pow_self.le)
  exact ⟨o,by omega,escala A k,ultimo f G,Y.trazo,
    by omega,Y.largo,by rw [Nat.add_sub_cancel];exact G.1,Y.final⟩

theorem clasica (h : Invierte y i j p q a b) (f : y%2=1) :
    CodexBVertice.EsV (2*T y) ∧
    CodexBCapaClasica.Impar a (2*T y) (i+p-1) ∧
    CodexBCapaClasica.Par b (2*T y) (j+q-1) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h.primera)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h.segunda)
  have U := h.impar
  have V := h.par
  rw [Nat.succ_sub_one] at U V
  have A := CodexBCapaClasica.salta (by rw [U,f] : iterar i a%2=1) h.izquierdo.1
  have B := CodexBCapaClasica.llega (by rw [V];omega : iterar j b%2=0) h.derecho.1
  rw [CodexBCapaClasica.reloj,h.izquierdo.2] at A
  rw [CodexBCapaClasica.reloj,h.derecho.2] at B
  exact ⟨A.1,A.2,B.2⟩

end CodexBDosBloquesEnUnaV
#print axioms CodexBDosBloquesEnUnaV.ultimo
#print axioms CodexBDosBloquesEnUnaV.cruza
#print axioms CodexBDosBloquesEnUnaV.clasica
