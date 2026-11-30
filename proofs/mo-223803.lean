import OMAStatements.S_mo_223803
import Mathlib

open Polynomial OMA.S_mo_223803

namespace OMA.P_mo_223803

theorem rel5 : MirRel 5 := by
  simp only [MirRel, mir]
  rw [show Finset.Icc 1 (5 - 1) = {1, 2, 3, 4} by decide]
  norm_num [Finset.sum_insert]
  try simp only [map_pow, map_natCast, map_ofNat]
  try ring_nf
  try reduce_mod_char
  try ring_nf
  try reduce_mod_char
  try ring_nf
  try reduce_mod_char
  try ring_nf

theorem rel7 : MirRel 7 := by
  simp only [MirRel, mir]
  rw [show Finset.Icc 1 (7 - 1) = {1, 2, 3, 4, 5, 6} by decide]
  norm_num [Finset.sum_insert]
  try simp only [map_pow, map_natCast, map_ofNat]
  try ring_nf
  try reduce_mod_char
  try ring_nf
  try reduce_mod_char
  try ring_nf
  try reduce_mod_char
  try ring_nf

theorem rel11 : MirRel 11 := by
  simp only [MirRel, mir]
  rw [show Finset.Icc 1 (11 - 1) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
  norm_num [Finset.sum_insert]
  try simp only [map_pow, map_natCast, map_ofNat]
  try ring_nf
  try reduce_mod_char
  try ring_nf
  try reduce_mod_char
  try ring_nf
  try reduce_mod_char
  try ring_nf

theorem rel13 : MirRel 13 := by
  simp only [MirRel, mir]
  rw [show Finset.Icc 1 (13 - 1) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} by decide]
  norm_num [Finset.sum_insert]
  try simp only [map_pow, map_natCast, map_ofNat]
  try ring_nf
  try reduce_mod_char
  try ring_nf
  try reduce_mod_char
  try ring_nf
  try reduce_mod_char
  try ring_nf

end OMA.P_mo_223803

theorem OMA.solution : type_of% @OMA.S_mo_223803.main := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact OMA.P_mo_223803.rel5
  · exact OMA.P_mo_223803.rel7
  · exact OMA.P_mo_223803.rel11
  · exact OMA.P_mo_223803.rel13
