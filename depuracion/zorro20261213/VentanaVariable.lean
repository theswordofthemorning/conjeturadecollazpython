/- Gatas y Ratón. Longitud de la primera visita con una ventana variable. -/
import LongitudVisita
namespace Franjas.VentanaLarga
open Salidas Reinicios AlturaVecinas Capas Plazos Cuarta Simultanea
set_option maxHeartbeats 6000000

theorem unico {k x y : Nat} (c : Coincide k x y) (p : x<2^k) (q : y<2^k) : x=y := by
  have a := identidad c
  have b : Nat.Coprime (2^k) (3^peso k y) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ (by decide))
  have d : 2^k ∣ 3^peso k y*(x-y) := by
    exact ⟨iterar k x-iterar k y,by rw [Nat.mul_sub,Nat.mul_sub]; omega⟩
  have f : 2^k ∣ 3^peso k y*(y-x) := by
    exact ⟨iterar k y-iterar k x,by rw [Nat.mul_sub,Nat.mul_sub]; omega⟩
  have u := b.dvd_of_dvd_mul_left d
  have v := b.dvd_of_dvd_mul_left f
  rcases Nat.lt_trichotomy x y with h|h|h
  · have := Nat.le_of_dvd (by omega : 0<y-x) v; omega
  · exact h
  have := Nat.le_of_dvd (by omega : 0<x-y) u; omega

theorem existeFila {k s x} (p : Admite k s x) : Existe s := by
  cases k
  · exact p
  exact p.1

def ventanaLibre (k : Nat) (s : Clave) (x : Nat) :=
  ancho k (baseFila s)+localiza k s x

theorem leerLibre {k s t x y} (p : Admite (18+k) s x) (q : Admite (18+k) t y)
    (a : x<2^(18+k)) (b : y<2^(18+k)) (eq : ventanaLibre k s x=ventanaLibre k t y) :
    s=t ∧ x=y := by
  unfold ventanaLibre at eq
  have e : s=t := by
    have i := sitio (k:=k) p
    have j := sitio (k:=k) q
    obtain ⟨u,hu,eu⟩ := existeFila p
    obtain ⟨v,hv,ev⟩ := existeFila q
    have d := List.all_eq_true.mp (List.all_eq_true.mp separadas u hu) v hv
    simp only [apartadas,eu,ev,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at d
    rcases d with (d|d)|d
    · exact d
    · have := Nat.le_trans juntar (crece (k:=k) d); omega
    · have := Nat.le_trans juntar (crece (k:=k) d); omega
  subst t
  exact ⟨rfl,unico (decodifica (k:=k) p q (Nat.add_left_cancel eq)) a b⟩


theorem longitudVariable {n h i J : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (u : 4≤J) (b : J≤15) (v : Visita n i J)
    (e : ∀ j<i, ¬Visita n j J) (k : Nat) (c : 10*(n%2^i)<2^(18+k)) :
    i≤39+k+ancho k 77317 := by
  obtain ⟨y,o,z,_,reg⟩ := hastaRetorno hn l
  obtain ⟨w,m,hw,g,pos,d,_,f,_⟩ := visitaVuelta y z reg
  have iw : i≤w := Nat.le_of_not_lt fun t =>
    e w t (subir u ⟨w,Nat.le_refl _,4,by have := g.1; omega,m,pos,by omega,f⟩)
  have pref := (residuo hn l).2.1
  have margen := comun hn l a u b v e
  let r := n%2^i
  have win (j : Nat) (hj : j<i-(39+k)) :=
    Quinto.ventana (k:=18+k) (j:=21+j) (by omega) reg g hw iw (by omega) (by omega)
  have bajo (j : Nat) (hj : j<i-(39+k)) : iterar (21+j) r<2^(18+k) := by
    have := escalar hn (Una.cociente81 (i:=i) (j:=21+j) l a (by omega))
      (l.1 (21+j) (by omega)).2.1
    unfold r; omega
  let code := fun j => ventanaLibre k (filaEn n (21+j)) (iterar (21+j) r)
  have cota : ∀ j<i-(39+k), code j<ancho k 77317 := by
    intro j hj
    have p := win j hj
    have h := Nat.add_lt_add_left (sitio (k:=k) p) (ancho k (baseFila (filaEn n (21+j))))
    exact Nat.lt_of_lt_of_le h (Nat.le_trans juntar (crece (cuentaFila (existeFila p)).2.1))
  have iny : ∀ j t, j<t → t<i-(39+k) → code j≠code t := by
    intro j t hj ht eq
    have x := leerLibre (win j (by omega)) (win t ht) (bajo j (by omega)) (bajo t ht) eq
    exact sinChoque hn l a u b v e reg g hw iw (by omega : 21≤21+j)
      (by omega : 21+j<21+t) (by omega) x.1 x.2
  have := palomar code cota iny
  omega

#print axioms unico
#print axioms leerLibre
#print axioms longitudVariable
end Franjas.VentanaLarga
