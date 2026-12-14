/- Palabras de peso exacto con prefijo controlado y récord estricto al final. -/
import AjustarMaximos
import TechoDelCorte

namespace Camaleonas
open Salidas TresUnos

structure Perfil (u q d c b k a y : Nat) : Prop where
  escala : 0<k
  unidad : y%3≠0
  objetivo : peso (u*k) y=q*k
  inferior : k≤50*a
  superior : a≤(d+2)*k
  holgura : 5*peso a y+17≤2*a ∧ 2*a≤5*peso a y+768
  inicio : Franja a y (2*a-5*peso a y)
  final_alto : ∀ t, a≤t → t<u*k → b*peso t y+c*(u*k-t)<b*(q*k)

theorem enlazar_maximo {u q c b k a v y n x : Nat}
    (ha : a+n=u*k) (hv : v+peso n x=q*k) (he : iterar a y=x) (hp : peso a y=v)
    (hm : MaximoPeso x c b n) :
    peso (u*k) y=q*k ∧ ∀ t, a≤t → t<u*k → b*peso t y+c*(u*k-t)<b*(q*k) := by
  constructor
  · rw [←ha,InicioTernario.peso_suma,he,hp,hv]
  intro t hs ht
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hs
  have hi := hm i (by omega)
  rw [InicioTernario.peso_suma,hp,he,show u*k-(a+i)=n-i by omega,←hv,
      Nat.mul_add,Nat.mul_add b v (peso n x)]
  omega

theorem perfil_desde_maximo {x u q d w c b e f n B : Nat}
    (hf : Escalon u q d w c b e f) (hx : x%3≠0)
    (hs : c*n<b*peso n x) (hu : f*peso n x≤e*n+B) (hm : MaximoPeso x c b n)
    (hk : 32768+10*(B+x.log2+400)≤escalaMaximo n (peso n x)) :
    let k := escalaMaximo n (peso n x)
    ∃ a y, Perfil u q d c b k a y ∧ iterar a y=x ∧ 3^(w*k)*y ≤ 2^(d*k+4*k/5) := by
  let k := escalaMaximo n (peso n x)
  let a := u*k-n
  let v := q*k-peso n x
  change 32768+10*(B+x.log2+400)≤k at hk
  obtain ⟨ha,hv,hl,ht,hm₁,hm₂⟩ := ajuste_maximo hf hs (Dirigir.peso_le n x) hu (Nat.le_trans (Nat.le_add_right _ _) hk)
  obtain ⟨y,hy,he,hp,hg,hc⟩ := prefijo_controlado hx (a:=a) (v:=v) hm₁
  obtain ⟨hq,hi⟩ := enlazar_maximo ha hv he hp hm
  have hh : a≤(d+2)*k := by
    change a≤(d+1)*k+B at ht
    rw [show d+2=d+1+1 by omega,Nat.succ_mul]; omega
  refine ⟨a,y,⟨by omega,hy,hq,hl,hh,?_,?_,hi⟩,he,
    coste_escala hf ht hm₂ (Nat.le_trans (Nat.le_add_left _ _) hk) hc⟩
  · rw [hp]; exact ⟨hm₁,hm₂⟩
  · rw [hp]; exact hg

theorem cortes_de_perfil {u q d w c b e f k a y : Nat} (he : Escalon u q d w c b e f)
    (hp : Perfil u q d c b k a y) :
    2*a<u*k ∧ (∀ t, 0<t → t<u*k → u*peso t y<q*t) ∧
    100*(2*peso (u*k/2) y)+k < 100*(q*k) := by
  have hk := hp.escala
  have ha := hp.superior
  have hh : 2*a<u*k := by cases he <;> omega
  refine ⟨hh,?_,?_⟩
  · intro t ht hl
    by_cases h : t≤a
    · have := (hp.inicio t h).1
      cases he <;> omega
    have := hp.final_alto t (by omega) hl
    cases he <;> omega
  · have := hp.final_alto (u*k/2) (by omega) (by omega)
    cases he <;> omega

theorem perfil_arbitrario {x u q d w c b e f B : Nat} (he : Escalon u q d w c b e f)
    (hx : x%3≠0) (hs : SinTecho x c b) (hu : ∀ n, f*peso n x≤e*n+B) (K : Nat) :
    ∃ k a y, K≤k ∧ Perfil u q d c b k a y ∧ iterar a y=x ∧ 3^(w*k)*y ≤ 2^(d*k+4*k/5) := by
  let J := K+(32768+10*(B+x.log2+400))
  obtain ⟨n,hn,ht,hm⟩ := maximos_arbitrarios hs (1000*(J+1))
  have hk := escala_grande he hn ht
  obtain ⟨a,y,hp,hy,hc⟩ := perfil_desde_maximo he hx ht (hu n) hm (Nat.le_trans (Nat.le_add_left _ _) hk)
  exact ⟨_,a,y,Nat.le_trans (Nat.le_add_right _ _) hk,hp,hy,hc⟩

#print axioms perfil_desde_maximo
#print axioms cortes_de_perfil
#print axioms perfil_arbitrario
end Camaleonas
