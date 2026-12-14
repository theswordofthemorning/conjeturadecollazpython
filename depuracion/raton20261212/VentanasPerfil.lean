/- Si el valor en el corte está acotado, dos tramos disjuntos de la primera
   mitad identifican por separado el origen y la entrada de la segunda mitad. -/
import EmpalmePerfil
namespace Camaleonas
open Salidas TresUnos

theorem origen_inicial {a y M : Nat} (ha : 30000+120*M≤a)
    (hr : 2*a≤5*peso a y+768) (hc : iterar a y≤2^M) :
    y<2^(3*a/8) := by
  have hl := Nat.le_trans (Dirigir.producto a y).1 (Nat.mul_le_mul_left _ hc)
  have ht := Nat.pow_le_pow_left hl 60
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_mul] at ht
  have hb : 2^(95*peso a y) ≤ 3^(peso a y*60) := by
    have hd := Nat.pow_le_pow_left (by decide : 2^19≤3^12) (5*peso a y)
    rw [←Nat.pow_mul,←Nat.pow_mul] at hd
    rwa [show 19*(5*peso a y)=95*peso a y by omega,
      show 12*(5*peso a y)=peso a y*60 by omega] at hd
  have hv := Nat.le_trans (Nat.mul_le_mul_right (y^60) hb) ht
  have hp : 2^((a+M)*60)<2^(95*peso a y)*(2^(3*a/8))^60 := by
    rw [←Nat.pow_mul,←Nat.pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  exact (Nat.pow_lt_pow_iff_left (n:=60) (by decide)).mp
    (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hv hp))

theorem origen_unico {i x y : Nat} (hx : x<2^i) (hy : y<2^i)
    (he : bits i x=bits i y) : x=y := by
  have hp : Transportable 1 0 (bits i x) (bits i y) := by
    rw [he]
    simp [Transportable,expresion]
  have hd := (admisible_iff i x y 1 0).mp hp
  simp only [Int.natCast_one,Int.one_mul,Int.sub_zero] at hd
  have ht := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_pow] at ht
  have hz := Nat.eq_zero_of_dvd_of_lt ht (by change ((x:Int)-y).natAbs<2^i; omega)
  omega

theorem impares_ventana {u q d w c b e f k a y : Nat} (he : Escalon u q d w c b e f)
    (hp : Perfil u q d c b k a y) :
    2*a/5≤u*k/2 ∧ digitos u*k≤peso (u*k/2-2*a/5) (iterar (2*a/5) y) := by
  have hk := hp.escala
  have hu := hp.superior
  have ha : 2*a/5≤u*k/2 := by have := (cortes_de_perfil he hp).1; omega
  have hr := (hp.inicio (2*a/5) (by omega)).1
  have hj := InicioTernario.peso_suma (u*k/2) (u*k-u*k/2) y
  rw [show u*k/2+(u*k-u*k/2)=u*k by omega,hp.objetivo] at hj
  have hh := InicioTernario.peso_suma (2*a/5) (u*k/2-2*a/5) y
  rw [Nat.add_sub_of_le ha] at hh
  have hb := Dirigir.peso_le (u*k-u*k/2) (iterar (u*k/2) y)
  refine ⟨ha,?_⟩
  cases he <;> simp [digitos] <;> omega

theorem ventanas_perfil {u q d w c b e f k a y M : Nat} (he : Escalon u q d w c b e f)
    (hk : 50*(30000+120*M)≤k) (hp : Candidata u q d w c b k a y)
    (hc : iterar a y≤2^M) :
    let i := 3*a/8
    let t := 2*a/5
    let h := u*k/2
    i+k/2000≤t ∧ t≤h ∧ y<2^i ∧
    (∀ r, r<2^i → bits i r=bits i y → r=y) ∧
    (∀ s, s<2^(limite u*k) → (Enlaza (digitos u*k) ((bits h y).drop t) s ↔ iterar h y=s)) := by
  have hl := hp.inferior
  have ho := origen_inicial (by omega : 30000+120*M≤a) hp.holgura.2 hc
  obtain ⟨ht,hw⟩ := impares_ventana he hp.toPerfil
  refine ⟨by omega,ht,ho,fun _ hr hb => origen_unico hr ho hb,?_⟩
  intro s hs
  have hv := (potencias_recorte he (by omega : 2≤k)).1
  have hy := Nat.lt_trans (Nat.max_lt.mp (caja he hp.toPerfil hp.corta)).2 hv
  let t := 2*a/5
  let n := u*k/2-t
  have hn : t+n=u*k/2 := Nat.add_sub_of_le ht
  have hd : (bits (u*k/2) y).drop t=bits n (iterar t y) := by
    rw [←hn,separar]
    have h := List.drop_left (l₁:=bits t y) (l₂:=bits n (iterar t y))
    rw [bits_largo] at h
    exact h
  have ht' : iterar (u*k/2) y=iterar n (iterar t y) := by rw [←sumar,hn]
  rw [ht'] at hy ⊢
  rw [hd]
  exact salida_unica hw hy (Nat.lt_trans hs hv)

#print axioms origen_inicial
#print axioms origen_unico
#print axioms impares_ventana
#print axioms ventanas_perfil
end Camaleonas
