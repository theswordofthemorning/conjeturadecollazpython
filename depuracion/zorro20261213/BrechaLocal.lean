/- Una colisión en un tramo, sin limitar su posición en el prefijo.
   Las dos cotas para la razón de pendientes y la codificación se
   reciben como hipótesis, al igual que la separación logarítmica. -/
import DensidadLocal
namespace Franjas.Frecuencia
open Salidas Reinicios AlturaVecinas Capas Plazos Escala Umbral Cuenta Estrecha
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 140000

def Local (r i L g : Nat) :=
  ∃ j q, 0<q ∧ j+q≤i ∧ q<tramo g L ∧
    768*2^q≤769*3^peso q (iterar j r) ∧ 768*3^peso q (iterar j r)≤769*2^q ∧
    iterar j r%81=iterar (j+q) r%81 ∧ Coincide L (iterar j r) (iterar (j+q) r)

theorem brechaLocal {n H i L g : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 H)
    (a : i≤H) (e : Primera n i) (sin : ¬Afin n i 1)
    (ini : 275985≤L) (m : g≤2374) (al : n%2^i≤1024*2^L) (ba : 512*2^L<n%2^i)
    (b : ∀ k<i, iterar k (n%2^i)≤9*(n%2^i))
    (rep : tramo g L < i → Local (n%2^i) i L g) (sep : Separa) :
    ∃ q≤i, 2^65536<q ∧ (q+1)^10000≤(2^L)^g ∧ ∃ p, Brecha (n%2^i) q p := by
  have h := Nat.mul_le_mul_right L m
  have u : tramo g L ≤ 2^(L/3) := Nat.pow_le_pow_right (by decide) (by omega)
  have t := Nat.le_trans u (Nat.pow_le_pow_right (by decide : 0<2) (by omega : L/3≤L))
  have r : 0<n%2^i := by omega
  have modo : ∃ q≤i, q+1≤tramo g L ∧ ∃ p, Brecha (n%2^i) q p := by
    by_cases c : tramo g L<i
    · obtain ⟨j,q,v,w,f,x,y,z,k⟩ := rep c
      rw [←Cuarta.sumar] at z k
      have p : ∀ d≤q, n%2^i≤iterar d (iterar j (n%2^i)) := by
        intro d hd
        rw [Cuarta.sumar]
        exact suelo hn (by omega) (l.1 _ (by omega)).1
      have vueltaLocal := mismo r p (by omega) x y (b j (by omega)) al z k
      exact ⟨q,by omega,by omega,vuelta r v p vueltaLocal⟩
    have := (Umbral.datos hn l a e).1
    exact ⟨i-1,by omega,by omega,_,necesaria hn l a e sin⟩
  obtain ⟨q,qi,qt,p,v⟩ := modo
  have j := excluye (by omega) ba v (Nat.le_trans qt u) (sep q p v.1 v.2.1)
  refine ⟨q,qi,j,?_,p,v⟩
  apply Nat.le_trans (Nat.pow_le_pow_left qt 10000)
  unfold tramo
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm L g]
  exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)

-- En g=1900 y d=2 el umbral de las ventanas es (3131+3−1900)/20000.
theorem unaEnDieciseis {E D : Nat}
    (h : 100000*20000*E<(400*251*1234+20000)*D) : 16*E<D := by omega

-- En g=2250 los dos extremos se obtienen con d=−2 y d=1.
theorem entreDos {E D : Nat}
    (l : 400*249*94*D<100000*20000*E+20000*D)
    (h : 100000*10000*E<(400*251*419+10000)*D) :
    10000*E>46*D ∧ 10000*E<421*D := by omega

#print axioms brechaLocal
#print axioms unaEnDieciseis
#print axioms entreDos
end Franjas.Frecuencia
