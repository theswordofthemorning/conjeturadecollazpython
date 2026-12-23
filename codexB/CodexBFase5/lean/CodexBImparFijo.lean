import CodexBVDeOmar

/- Codex B · Se conserva al viajero a, sin elegir su valor.
   En la V del primer paso impar se puede traer el otro brazo
   desde cualquier residuo, incluso si 3 divide a. -/
namespace CodexBImparFijo
open Reinicios CodexBResiduoTrazo CodexBRelojMixto
open CodexBVPrescrita CodexBVertice CodexBPrimeraV CodexBAlturaClasica
open IgualdadIdentitaria
variable {x y v J K H w m n r a : ℕ}

theorem derecho (g : EsV v) (l : r<modulo J K)
    (f : ∀ d≥H, Universal J K d w) (u : H+2*w+2≤m) :
    ∃ x, Desde J K r x ∧ Brazo v (2*v) x m ∧ ∀ i≤m, v<camino i x := by
  let d := m-(2*w+2)
  obtain ⟨x,p,e,t⟩ := f d (by unfold d;omega) r l (alto v w)
    (CodexBPasoTernario.unidad (2*v) (by unfold EsV at g;omega) _)
  rw [show m=d+w+(w+2) by unfold d;omega]
  exact ⟨x,⟨p,e⟩,derecha g t,
    fun _ k=>hasta (y:=2*v) (k:=w+2) t (by unfold EsV at g;omega) (by omega) k⟩

theorem cualquiera (g : EsV v) (l : r<589824)
    (p : Brazo v (impar v) y n) (u : 239016≤m) :
    ∃ x, Desde 16 2 r x ∧ Par v x y (m-1) n ∧ ∀ i<m, v<camino i x := by
  obtain ⟨x,h,t,f⟩ := derecho g (J:=16) (K:=2) (H:=238977) (w:=18)
    (m:=m-1) l (fun _=>CodexBComunes18.dieciocho) (by omega)
  exact ⟨x,h,par g t p,fun _ q=>f _ (by omega)⟩

theorem fija (p : a%2=1) (l : r<589824) (u : 239016≤m) :
    ∃ x, Desde 16 2 r x ∧ a<x ∧ camino (m-1) x=2*(3*a+1) ∧
      camino m x=3*a+1 ∧ Unico x a m 1 ∧ ∀ i<m, 3*a+1<camino i x := by
  have g : EsV (3*a+1) := by unfold EsV;omega
  have t : Brazo (3*a+1) (impar (3*a+1)) a 0 := by
    rw [show impar (3*a+1)=a by unfold impar;omega]
    exact ⟨rfl,paso_impar p,fun i h=>by rw [show i=0 by omega,camino];omega⟩
  obtain ⟨x,h,k,f⟩ := cualquiera g l t u
  obtain ⟨b,_,e,_,q⟩ := clasica k
  rw [Nat.sub_add_cancel (by omega : 1≤m)] at e q
  have j := f 0 (by omega)
  rw [camino] at j
  exact ⟨x,h,by omega,b,e,q,f⟩

end CodexBImparFijo

#print axioms CodexBImparFijo.derecho
#print axioms CodexBImparFijo.cualquiera
#print axioms CodexBImparFijo.fija

