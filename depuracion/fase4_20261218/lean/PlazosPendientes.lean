import CimaCiclo
import AvisoPrevio
import MinimoAbierto

/- Dos familias que adelantan el último plazo de la criba en los 446.
   Se dejan explícitas las dos ausencias de bandas del recuento. -/
namespace PlazosPendientes
open Salidas Reinicios AvisoPrevio PrecioLibre CimaCiclo MinimoAbierto
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem paso_corto (q : Nat) :
    0<5157142856607+2^11*q ∧
    5157142856607+2^11*q < 5507163782911+3^7*q ∧
    iterar 11 (5157142856607+2^11*q)=5507163782911+3^7*q := by
  have e := (alzar 11 5157142856607 q).1
  rw [show iterar 11 5157142856607=5507163782911 by decide +kernel,
      show peso 11 5157142856607=7 by decide +kernel] at e
  exact ⟨by omega,by omega,e⟩

theorem en_cero (u q : Nat) (h : 7≤u) :
    visita (5507163782911+3^u*q) 0 := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
  rw [Nat.pow_add,Nat.mul_assoc]
  obtain ⟨p,r,t⟩:=paso_corto (3^k*q)
  exact ⟨_,_,p,r,t⟩

theorem puente (q : Nat) :
    0 < 1440862894823+2^9*3^326*q ∧
    1440862894823+2^9*3^326*q < 1776647942143+2^526*q ∧
    iterar 526 (1776647942143+2^526*q)=iterar 9 (1440862894823+2^9*3^326*q) := by
  have h:=familia (j:=526) (d:=9) (x:=1776647942143) (y:=1440862894823)
    (a:=1) (b:=3^326) (by decide +kernel) q
  simpa only [Nat.mul_one] using h

theorem adelanto (u : Nat) :
    finito (raiz 1776647942143 526) u ∧
    ∀ q, visita (1776647942143+2^526*(3^u*q)) 526 := by
  constructor
  · apply inmediato (by unfold valido; decide +kernel)
    apply Or.inl
    exact ⟨9,1440862894823,by decide +kernel, Nat.le_trans (by decide +kernel) (Nat.le_add_right _ _),by
      have hw : peso 526 1776647942143=333:=by decide +kernel
      have hp : peso 9 1440862894823=7:=by decide +kernel
      simp only [raiz,hw,hp,precio]
      decide +kernel⟩
  intro q
  obtain ⟨p,r,t⟩:=puente (3^u*q)
  exact ⟨_,_,p,r,t.symm⟩

theorem abierto_corto (s : BandasLibres.libre 541 342 6 5507163782911 11459599834948)
    {u : Nat} (k : u≤6) : ¬finito (raiz 5507163782911 541) u := by
  intro f
  exact abierto (a:=raiz 5507163782911 541) (by unfold valido; decide +kernel) (by decide +kernel)
    (u:=6) s (afina f k)

theorem abierto_largo (s : BandasLibres.libre 535 338 16 881989193575 1450105764808)
    {u : Nat} (k : u≤16) : ¬finito (raiz 881989193575 535) u := by
  intro f
  exact abierto (a:=raiz 881989193575 535) (by unfold valido; decide +kernel) (by decide +kernel)
    (u:=16) s (afina f k)

#print axioms en_cero
#print axioms puente
#print axioms adelanto
#print axioms abierto_corto
#print axioms abierto_largo
end PlazosPendientes
