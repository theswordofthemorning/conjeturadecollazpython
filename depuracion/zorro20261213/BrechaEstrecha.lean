/- Extracción de una repetición en las fechas seleccionadas. La premisa
   CupoEn conserva explícitamente lo que debe codificar el recuento. -/
import RetornoEstrecho
namespace Franjas.Estrecha
open Salidas Reinicios AlturaVecinas Capas Plazos Escala Umbral Cuenta
set_option maxHeartbeats 5000000

def fecha (j : Nat) := 21+(muestra j).1
def limite (N L : Nat) := 25781*N+L+22

theorem orden {j k : Nat} (h : j<k) : fecha j < fecha k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have a : fecha k < fecha (k+1) := Nat.add_lt_add_left (avance k).1 21
    rcases Nat.eq_or_lt_of_le (by omega : j≤k) with e|l
    · exact e.symm ▸ a
    exact Nat.lt_trans (ih l) a

theorem antes {N j : Nat} (h : j≤N) : fecha j ≤ 21+25781*N :=
  Nat.add_le_add_left (Nat.le_trans (tope j) (Nat.mul_le_mul_left _ h)) _

def CupoEn (n r L N : Nat) :=
  ∃ f : Nat → Nat, (∀ j≤N, f j<N) ∧
    ∀ j k, j<k → k≤N → f j=f k →
      (∃ b≤135, PendienteEn n (fecha j) b ∧ PendienteEn n (fecha k) b) ∧
      iterar (fecha j) r%81=iterar (fecha k) r%81 ∧
      Coincide L (iterar (fecha j) r) (iterar (fecha k) r)

theorem ciclo {n H i L N : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 H)
    (a : i≤H) (t : limite N L ≤ i)
    (alto : n%2^i ≤ 1024*2^L) (bajo : 256*(21+25781*N) ≤ n%2^i)
    (c : CupoEn n (n%2^i) L N) :
    ∃ q≤i, q+1≤limite N L ∧ ∃ p, Brecha (n%2^i) q p := by
  unfold limite at *
  have hr : 0<n%2^i := by omega
  have guarda (j b : Nat) (hj : j≤N) (e : PendienteEn n (fecha j) b) :
      Franja (n%2^i) b (iterar (fecha j) (n%2^i)) := by
    have tj := antes hj
    have w := (levantarHasta (n:=n) (i:=i) (j:=fecha j) (by omega)).2
    unfold PendienteEn at e
    rw [w] at e
    exact Cuenta.altura hr (fun k v => suelo hn (by omega) (l.1 _ (by omega)).1)
      (by omega) e.1 e.2
  obtain ⟨f,hf,h⟩ := c
  apply Classical.byContradiction
  intro no
  apply Nat.not_succ_le_self N
  apply palomar f (fun j hj => hf j (by omega))
  intro j k jk kn rep
  obtain ⟨⟨b,hb,u,v⟩,s,w⟩ := h j k jk (by omega) rep
  have z := recuperar alto hb (guarda j b (by omega) u) (guarda k b (by omega) v) s w
  have o := orden jk
  have p := antes (show k≤N by omega)
  let x := iterar (fecha j) (n%2^i)
  have reg : iterar (fecha k-fecha j) x = x := by
    unfold x
    rw [Cuarta.sumar,show fecha j+(fecha k-fecha j)=fecha k by omega,z]
  have piso : ∀ d≤fecha k-fecha j, n%2^i ≤ iterar d x := by
    intro d hd
    unfold x
    rw [Cuarta.sumar]
    exact suelo hn (by omega) (l.1 _ (by omega)).1
  exact no ⟨fecha k-fecha j,by omega,by omega,vuelta hr (by omega) piso reg⟩

theorem brecha {n H i L N : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 H)
    (a : i≤H) (e : Primera n i) (sin : ¬Afin n i 1)
    (alto : n%2^i ≤ 1024*2^L) (bajo : 256*(21+25781*N) ≤ n%2^i)
    (c : limite N L ≤ i → CupoEn n (n%2^i) L N) :
    ∃ q≤i, q+1≤limite N L ∧ ∃ p, Brecha (n%2^i) q p := by
  by_cases t : limite N L ≤ i
  · exact ciclo hn l a t alto bajo (c t)
  have := (Umbral.datos hn l a e).1
  exact ⟨i-1,by omega,by omega,_,necesaria hn l a e sin⟩

theorem tardia {n H h i L N : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 H)
    (a : i≤H) (e : Primera n i) (sin : ¬Afin n i 1)
    (hi : h≤i) (rel : i^11≤h^20)
    (alto : n%2^i ≤ 1024*2^L) (bajo : 256*(21+25781*N) ≤ n%2^i)
    (c : limite N L ≤ h → CupoEn n (n%2^i) L N) :
    ∃ q≤i, (q+1)^11≤(limite N L)^20 ∧ ∃ p, Brecha (n%2^i) q p := by
  by_cases t : limite N L ≤ h
  · obtain ⟨q,qi,qk,y⟩ := ciclo hn l a (Nat.le_trans t hi) alto bajo (c t)
    refine ⟨q,qi,Nat.le_trans (Nat.pow_le_pow_left qk 11) ?_,y⟩
    exact Nat.pow_le_pow_right (by omega : 0<limite N L) (by decide : 11≤20)
  have := (Umbral.datos hn l a e).1
  refine ⟨i-1,by omega,?_,_,necesaria hn l a e sin⟩
  rw [Nat.sub_add_cancel (by omega : 1≤i)]
  exact Nat.le_trans rel (Nat.pow_le_pow_left (by omega : h≤limite N L) 20)

#print axioms ciclo
#print axioms brecha
#print axioms tardia
end Franjas.Estrecha
