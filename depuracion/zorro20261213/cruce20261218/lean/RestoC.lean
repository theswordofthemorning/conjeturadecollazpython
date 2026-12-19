import PerfilC

namespace PrefijoC
open Salidas Reinicios PrecioLateral Precio Cota IgualdadIdentitaria QuinceMenos Letras
theorem comparte {x n j : Nat} (e : iterar j n=x) (h : 3≤x) (a : x<3*n)
    (l : Elige x 0) : Baja n := by
  obtain ⟨k,q⟩ := alcanza l
  change iterar k x = iterar k (x/3) at q
  exact ⟨x/3,by omega,by omega,encuentro (i:=j+k) (j:=k) (by rw [sumar,e,q])⟩

theorem falta {r t : Nat} (hr : r ∈ pendientes) (hw : peso 16 r = 11)
    (hp : iterar 16 (inicio r t)%8=2) (hn : ¬ Baja (inicio r t)) :
    etiqueta r=2 ∧ iterar 16 (inicio r t)%16=2 ∧
      Elige (iterar 20 (inicio r t)) 1 ∧
      codifica (marca (iterar 16 (inicio r t))) (palabra 4 (iterar 16 (inicio r t))) true =
        (true,[false,true,false,true]) := by
  obtain ⟨ha,hb,hc,_⟩ := limites hr hw
  have h : grupo r=0 := by
    apply Classical.byContradiction
    intro f
    exact hn (casoC hr (by omega) hp)
  have rem := (prefijo r t).1
  rw [salto,hw,show 3^11*9=1594323 by decide] at rem
  have hn' : inicio r t=r+589824*t := rfl
  have pl : x0 r ≥ 3 := by
    suffices 3^11*r ≤ 2^16*x0 r by omega
    simpa [hw,x0] using BasesPadres.cota 16 r
  have e : x0 r%3=2 := by
    apply Classical.byContradiction
    intro q
    have a : iterar 16 (inicio r t)%3=1 := by omega
    apply hn (comparte (j:=16) rfl (by omega) (by omega) ?_)
    have z := Elige.decide _ a
    rwa [show iterar 16 (inicio r t)%2=0 by omega] at z
  have b : iterar 16 (inicio r t)%16=2 := by
    apply Classical.byContradiction
    intro i
    have u := pipp _ (show iterar 16 (inicio r t)%16=10 by omega)
    apply hn
    refine ⟨iterar (16+4) (inicio r t), BasesPadres.positivo _ _ (by omega), ?_,adelante _ _⟩
    rw [sumar]
    omega
  have g := pip _ b
  have u : 16*iterar 20 (inicio r t) = 9*iterar 16 (inicio r t)+14 := by
    rw [show 20=16+4 by rfl,sumar,g.2]
  have a : iterar 20 (inicio r t)%3=2 := by omega
  obtain ⟨s,hs⟩ := elige (by omega : iterar 20 (inicio r t)%3≠0)
  have l : s=1 := by
    have := indice hs
    apply Classical.byContradiction
    intro bs
    rw [show s=0 by omega] at hs
    exact hn (comparte (j:=20) rfl (by omega) (by omega) hs)
  rw [l] at hs
  refine ⟨?_,b,hs,?_⟩
  · rw [grupo, ite_eq_left hw] at h
    simp [etiqueta,h,hw,e]
  · have m : marca (iterar 16 (inicio r t)) = false := by
      simp [marca,show iterar 16 (inicio r t)%3=2 by omega]
    rw [m,g.1]
    rfl

#print axioms falta
end PrefijoC
