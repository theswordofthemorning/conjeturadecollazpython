/- Se comprueban dos palabras generadas independientemente. La segunda incluye
   la posible entrada sobrante de una longitud impar. -/
import SufijoTernario
namespace Camaleonas
open Salidas TresUnos

def cuentaHasta (W : Palabra) (i : Nat) := (W.take i).count true

def Forma (u q d c b k a : Nat) (W : Palabra) : Prop :=
  let S := cuentaHasta W
  S (u*k)=q*k ∧ k≤50*a ∧ a≤(d+2)*k ∧
  (5*S a+17≤2*a ∧ 2*a≤5*S a+768) ∧
  (∀ t, t≤a → 5*S t≤2*t ∧ 2*t≤5*S t+(2*a-5*S a)) ∧
  ∀ t, a≤t → t<u*k → b*S t+c*(u*k-t)<b*(q*k)

theorem forma_iff {u q d w c b e f k a y : Nat} (he : Escalon u q d w c b e f)
    (hk : 0<k) (hy : y%3≠0) :
    Forma u q d c b k a (bits (u*k) y) ↔ Perfil u q d c b k a y := by
  have hs (i : Nat) (hi : i≤u*k) : cuentaHasta (bits (u*k) y) i=peso i y :=
    contar_prefijo y i (u*k) hi
  unfold Forma
  dsimp only
  rw [hs _ (Nat.le_refl _)]
  constructor
  · rintro ⟨ho,hl,hu,hr,hi,hf⟩
    have ha : a≤u*k := by cases he <;> omega
    rw [hs a ha] at hr hi
    refine ⟨hk,hy,ho,hl,hu,hr,?_,?_⟩
    · intro t ht
      have hp := hi t ht
      rw [hs t (Nat.le_trans ht ha)] at hp
      exact hp
    · intro t ht hu
      rw [←hs t (by omega)]
      exact hf t ht hu
  intro hp
  have ha : a≤u*k := by have := (cortes_de_perfil he hp).1; omega
  rw [hs a ha]
  refine ⟨hp.objetivo,hp.inferior,hp.superior,hp.holgura,?_,?_⟩
  · intro t ht
    rw [hs t (Nat.le_trans ht ha)]
    exact hp.inicio t ht
  intro t ht hu
  rw [hs t (by omega)]
  exact hp.final_alto t ht hu

def juntarMitades (j r s : Nat) :=
    bits (j/2) r ++ bits (j-j/2) s

theorem juntar_real (j r : Nat) :
    juntarMitades j r (iterar (j/2) r)=bits j r := by
  unfold juntarMitades
  rw [←separar,Nat.add_sub_of_le (by omega)]

structure Partida (u q d w c b k a r s : Nat) : Prop where
  unidad : r%3≠0
  pequena : 3^(w*k)*r≤2^(d*k+4*k/5)
  salida : s<2^(limite u*k)
  forma : Forma u q d c b k a (juntarMitades (u*k) r s)
  enlace : Enlaza (digitos u*k) ((bits (u*k/2) r).drop (recorte u*k)) s

theorem partida_iff {u q d w c b e f k a r s : Nat} (he : Escalon u q d w c b e f)
    (hk : 2≤k) :
    Partida u q d w c b k a r s ↔ Candidata u q d w c b k a r ∧ iterar (u*k/2) r=s := by
  constructor
  · intro hp
    obtain ⟨y,_,hy,hw⟩ := levantar (juntarMitades (u*k) r s) 0
    have hl : (juntarMitades (u*k) r s).length=u*k := by
      simp only [juntarMitades,List.length_append,bits_largo]
      omega
    rw [hl] at hw
    have hu : bits (u*k/2) r=bits (u*k/2) y := by
      have ha := hw.symm.trans (juntar_real (u*k) y).symm
      exact List.append_inj_left ha (by simp [bits_largo])
    have hf := hp.forma
    rw [←hw] at hf
    have hq := (forma_iff he (by omega) hy).mp hf
    have hd := hp.enlace
    rw [hu] at hd
    have hs := (sufijo_exacto he hk hq (by have := hp.unidad; omega) hp.pequena hu hp.salida).mp hd
    have hm := hp.forma
    rw [←hs,juntar_real] at hm
    exact ⟨candidata_de_perfil he hk ((forma_iff he (by omega) hp.unidad).mp hm) hp.pequena,hs⟩
  rintro ⟨hp,rfl⟩
  have hs := (Nat.max_lt.mp (caja he hp.toPerfil hp.corta)).2
  refine ⟨hp.unidad,hp.corta,hs,?_,?_⟩
  · rw [juntar_real]
    exact (forma_iff he hp.escala hp.unidad).mpr hp.toPerfil
  exact (sufijo_exacto he hk hp.toPerfil (by have := hp.unidad; omega) hp.corta rfl hs).mpr rfl

def CrecenPartidas :=
  ∀ A : Nat, ∃ K : Nat, ∀ u q d w c b e f k a r s : Nat,
    Escalon u q d w c b e f → K≤k → Partida u q d w c b k a r s →
    2^a*A < 3^(peso a r)*r

theorem equivalente_partidas : Universal ↔ CrecenPartidas := by
  rw [equivalente_candidatas]
  constructor
  · intro h A
    obtain ⟨K,hk⟩ := h A
    refine ⟨K+2,?_⟩
    intro u q d w c b e f k a r s he ht hp
    exact hk _ _ _ _ _ _ _ _ _ _ _ he (by omega) ((partida_iff he (by omega)).mp hp).1
  intro h A
  obtain ⟨K,hk⟩ := h A
  refine ⟨K+2,?_⟩
  intro u q d w c b e f k a y he ht hp
  exact hk _ _ _ _ _ _ _ _ _ _ _ _ he (by omega) ((partida_iff he (by omega)).mpr ⟨hp,rfl⟩)

#print axioms forma_iff
#print axioms partida_iff
#print axioms equivalente_partidas
end Camaleonas
